import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutParts
import NlsGge.InfiniteVolume.Hierarchy.LocalizationProduct

/-! CP7 HI-14 (static, r71): `H^k` norm calculus on the line: sums, monotonicity, derivative shifts, real/imaginary parts,
and the packaged predicate `Bd k N C F` (`F` smooth, compactly supported, `‖F‖²_{H^k} ≤ C N`). -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe MeasureTheory

theorem hcs_iter {g : ℝ → ℂ} (hc : HasCompactSupport g) (m : ℕ) : HasCompactSupport (iteratedDeriv m g) := by
  induction m with
  | zero => simpa using hc
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem integrable_sq_iter {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (m : ℕ) :
    Integrable (fun x => ‖iteratedDeriv m g x‖ ^ 2) := by
  have hcont : Continuous (fun x => ‖iteratedDeriv m g x‖ ^ 2) := ((iteratedDeriv_smooth hg m).continuous.norm).pow 2
  refine hcont.integrable_of_hasCompactSupport ?_
  exact (hcs_iter hc m).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)

theorem lineSobolev_sum {ι : Type*} (s : Finset ι) (k : ℕ) (F : ι → ℝ → ℂ) (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i))
    (hc : ∀ i ∈ s, HasCompactSupport (F i)) :
    lineSobolevNormSq k (fun x => ∑ i ∈ s, F i x) ≤ (s.card : ℝ) * ∑ i ∈ s, lineSobolevNormSq k (F i) := by
  classical
  unfold lineSobolevNormSq
  have hper : ∀ m : ℕ, ∫ x, ‖iteratedDeriv m (fun y => ∑ i ∈ s, F i y) x‖ ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, ∫ x, ‖iteratedDeriv m (F i) x‖ ^ 2 := by
    intro m
    have hder : ∀ x, iteratedDeriv m (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, iteratedDeriv m (F i) x := fun x =>
      iteratedDeriv_fun_sum (fun i hi => (hF i hi).contDiffAt.of_le (by exact_mod_cast le_top))
    have hint : Integrable (fun x => (s.card : ℝ) * ∑ i ∈ s, ‖iteratedDeriv m (F i) x‖ ^ 2) :=
      (integrable_finset_sum _ fun i hi => integrable_sq_iter (hF i hi) (hc i hi) m).const_mul _
    calc _ ≤ ∫ x, (s.card : ℝ) * ∑ i ∈ s, ‖iteratedDeriv m (F i) x‖ ^ 2 := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hint (ae_of_all _ fun x => ?_)
          simp only [hder]
          have h1 : ‖∑ i ∈ s, iteratedDeriv m (F i) x‖ ≤ ∑ i ∈ s, ‖iteratedDeriv m (F i) x‖ := norm_sum_le _ _
          calc _ ≤ (∑ i ∈ s, ‖iteratedDeriv m (F i) x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ ≤ _ := sq_sum_le_card_mul_sum_sq
      _ = _ := by
          rw [integral_const_mul, integral_finset_sum _ fun i hi => integrable_sq_iter (hF i hi) (hc i hi) m]
  calc _ ≤ ∑ m ∈ Finset.range (k + 1), (s.card : ℝ) * ∑ i ∈ s, ∫ x, ‖iteratedDeriv m (F i) x‖ ^ 2 :=
        Finset.sum_le_sum fun m _ => hper m
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

theorem lineSobolev_nonneg (k : ℕ) (g : ℝ → ℂ) : 0 ≤ lineSobolevNormSq k g :=
  Finset.sum_nonneg fun m _ => integral_nonneg fun x => by positivity

theorem lineSobolev_mono_k {k k' : ℕ} (h : k ≤ k') (g : ℝ → ℂ) : lineSobolevNormSq k g ≤ lineSobolevNormSq k' g := by
  unfold lineSobolevNormSq
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
    fun m _ _ => integral_nonneg fun x => by positivity

theorem lineSobolev_iter_le {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (m j : ℕ) :
    lineSobolevNormSq j (iteratedDeriv m g) ≤ lineSobolevNormSq (j + m) g := by
  unfold lineSobolevNormSq
  have e : ∀ i, ∫ x, ‖iteratedDeriv i (iteratedDeriv m g) x‖ ^ 2 = ∫ x, ‖iteratedDeriv (m + i) g x‖ ^ 2 := fun i => by
    rw [iteratedDeriv_iter_add_cplx]
  simp only [e]
  have h2 := Finset.sum_Ico_eq_sum_range (fun i => ∫ x, ‖iteratedDeriv i g x‖ ^ 2) m (m + (j + 1))
  have h3 : m + (j + 1) - m = j + 1 := by omega
  rw [h3] at h2
  rw [← h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => integral_nonneg fun x => by positivity
  intro i hi
  rw [Finset.mem_Ico] at hi
  rw [Finset.mem_range]; omega


theorem lineSobolev_re_le {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (j : ℕ) :
    lineSobolevNormSq j (fun x => (((g x).re : ℝ) : ℂ)) ≤ lineSobolevNormSq j g := by
  unfold lineSobolevNormSq
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨Λ, hΛ1, hΛ2⟩ : ∃ Λ : ℂ →L[ℝ] ℂ, (∀ z, Λ z = (((z).re : ℝ) : ℂ)) ∧ ‖Λ‖ ≤ 1 :=
    ⟨Complex.ofRealCLM.comp Complex.reCLM, fun z => by simp, by
      refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_)
      simp [Complex.abs_re_le_norm]⟩
  have e : (fun x => (((g x).re : ℝ) : ℂ)) = fun x => Λ (g x) := funext fun y => (hΛ1 (g y)).symm
  refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (integrable_sq_iter hg hc i) (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [e, iteratedDeriv_clm_comp Λ i g hg x]
  have : ‖Λ (iteratedDeriv i g x)‖ ≤ ‖iteratedDeriv i g x‖ :=
    (Λ.le_opNorm _).trans (by nlinarith [norm_nonneg (iteratedDeriv i g x)])
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

theorem lineSobolev_im_le {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (j : ℕ) :
    lineSobolevNormSq j (fun x => (((g x).im : ℝ) : ℂ)) ≤ lineSobolevNormSq j g := by
  unfold lineSobolevNormSq
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨Λ, hΛ1, hΛ2⟩ : ∃ Λ : ℂ →L[ℝ] ℂ, (∀ z, Λ z = (((z).im : ℝ) : ℂ)) ∧ ‖Λ‖ ≤ 1 :=
    ⟨Complex.ofRealCLM.comp Complex.imCLM, fun z => by simp, by
      refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_)
      simp [Complex.abs_im_le_norm]⟩
  have e : (fun x => (((g x).im : ℝ) : ℂ)) = fun x => Λ (g x) := funext fun y => (hΛ1 (g y)).symm
  refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (integrable_sq_iter hg hc i) (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [e, iteratedDeriv_clm_comp Λ i g hg x]
  have : ‖Λ (iteratedDeriv i g x)‖ ≤ ‖iteratedDeriv i g x‖ :=
    (Λ.le_opNorm _).trans (by nlinarith [norm_nonneg (iteratedDeriv i g x)])
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

/-- `F` smooth, compactly supported, `‖F‖²_{H^k} ≤ C N` -/
def Bd (k : ℕ) (N C : ℝ) (F : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ lineSobolevNormSq k F ≤ C * N

theorem hcs_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ) (h : ∀ i ∈ s, HasCompactSupport (F i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact this

theorem Bd_mono {k : ℕ} {N C C' : ℝ} {F : ℝ → ℂ} (h : Bd k N C F) (hN : 0 ≤ N) (hC : C ≤ C') : Bd k N C' F :=
  ⟨h.1, h.2.1, h.2.2.trans (mul_le_mul_of_nonneg_right hC hN)⟩

theorem Bd_sum {ι : Type*} (s : Finset ι) {k : ℕ} {N C : ℝ} (F : ι → ℝ → ℂ) (hF : ∀ i ∈ s, Bd k N C (F i)) :
    Bd k N ((s.card : ℝ) * ((s.card : ℝ) * C)) (fun x => ∑ i ∈ s, F i x) := by
  refine ⟨ContDiff.sum fun i hi => (hF i hi).1, ?_, ?_⟩
  · exact hcs_sum s F fun i hi => (hF i hi).2.1
  · calc _ ≤ (s.card : ℝ) * ∑ i ∈ s, lineSobolevNormSq k (F i) :=
          lineSobolev_sum s k F (fun i hi => (hF i hi).1) (fun i hi => (hF i hi).2.1)
      _ ≤ (s.card : ℝ) * ∑ i ∈ s, C * N :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => (hF i hi).2.2) (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem Bd_const_mul {k : ℕ} {N C : ℝ} {F : ℝ → ℂ} (h : Bd k N C F) (c : ℂ) (hc : ‖c‖ = 1) :
    Bd k N C (fun x => c * F x) := by
  refine ⟨contDiff_const.mul h.1, h.2.1.mul_left, le_trans (le_of_eq ?_) h.2.2⟩
  unfold lineSobolevNormSq
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1; funext x
  rw [iteratedDeriv_const_mul c (h.1.contDiffAt.of_le (by exact_mod_cast le_top)), norm_mul, hc, one_mul]

theorem Bd_mul {j : ℕ} {N C B : ℝ} {Θ h : ℝ → ℂ} (hΘ : ContDiff ℝ ∞ Θ) (hB : 0 ≤ B)
    (hS : ∀ i, i ≤ j → ∀ x, ‖iteratedDeriv i Θ x‖ ≤ B) (hh : Bd j N C h) :
    Bd j N ((((j + 1) ^ 3 * 4 ^ j : ℕ) : ℝ) * (((j : ℝ) + 1) * B) ^ 2 * C) (fun y => Θ y * h y) := by
  refine ⟨hΘ.mul hh.1, hh.2.1.mul_left, ?_⟩
  have h1 := lineSobolev_mul_le j Θ h hΘ hh.1 hh.2.1 (fun _ => B) hS
  have hsum : ∑ i ∈ Finset.range (j + 1), |B| = ((j : ℝ) + 1) * B := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_of_nonneg hB]; push_cast; ring
  rw [hsum] at h1
  calc _ ≤ _ := h1
    _ ≤ (((j + 1) ^ 3 * 4 ^ j : ℕ) : ℝ) * (((j : ℝ) + 1) * B) ^ 2 * (C * N) :=
        mul_le_mul_of_nonneg_left hh.2.2 (by positivity)
    _ = _ := by ring

end NlsGge.InfiniteVolume.Hierarchy
end
