import NlsGge.InfiniteVolume.Hierarchy.UniquenessCauchy
import NlsGge.InfiniteVolume.Hierarchy.UniquenessLimit
import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs

/-!
# HI-01 helper (hard-chain, round 53): the cutoff constant


IN-GEVREY-CUTOFF `IsGevrey`), `‖a_S^{(k)}‖_∞ ≤ k!(4/S)^k` (Cauchy, `UniquenessCauchy`), the product rule and
`S, L ≥ 1`:  `Σ_k h^k ‖∂^k(a_S χ(·/L))‖_∞/(k!)² ≤ C` uniformly in `S, L ≥ 1`, `0 < h ≤ 1`.

`cutoff_constant` gives `G` with `‖∂^k(a_S χ(·/L))(x)‖ ≤ G_k` for all `S, L ≥ 1`, `x`, and `Σ G_k/(k!)² < ∞`;
`cutoff_constant_sum` gives `Σ h^k G_k/(k!)² ≤ Σ G_k/(k!)²` for `0 ≤ h ≤ 1` — exactly the hypotheses of
`cutoff_transfer`.  (The Gevrey constant convention of `IsGevrey` is `|χ^{(n)}| ≤ C^{n+1}(n!)^{3/2}`.)
-/

set_option autoImplicit false
noncomputable section
open Set

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

/-- `Ψ(y) = Φ(y)` on the real line -/
def Psi (y : ℝ) : ℂ := Phi y

theorem iteratedDeriv_Psi (k : ℕ) : iteratedDeriv k Psi = fun y : ℝ => iteratedDeriv k Phi (y : ℂ) :=
  iteratedDeriv_Phi_ofReal k

theorem differentiable_iteratedDeriv_Psi (k : ℕ) : Differentiable ℝ (iteratedDeriv k Psi) := by
  rw [iteratedDeriv_Psi]
  intro y
  have hd : HasDerivAt (iteratedDeriv k Phi) (iteratedDeriv (k + 1) Phi (y : ℂ)) (y : ℂ) := by
    rw [iteratedDeriv_succ]
    exact ((analyticOnNhd_iteratedDeriv_Phi k) _ (ofReal_mem_strip y)).differentiableAt.hasDerivAt
  exact hd.comp_ofReal.differentiableAt

theorem contDiff_Psi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Psi :=
  contDiff_of_differentiable_iteratedDeriv fun m _ => differentiable_iteratedDeriv_Psi m

theorem weightS_eq_Psi (S x : ℝ) : ((weightS S x : ℝ) : ℂ) = Psi (S⁻¹ * x) := by
  rw [Psi, Phi_ofReal, weightS]
  congr 4
  ring

theorem norm_iteratedDeriv_weightS_le {S : ℝ} (hS : 1 ≤ S) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun x => ((weightS S x : ℝ) : ℂ)) x‖ ≤ k.factorial * 4 ^ k := by
  have hfun : (fun x => ((weightS S x : ℝ) : ℂ)) = fun x => Psi (S⁻¹ * x) := funext (weightS_eq_Psi S)
  rw [hfun, iteratedDeriv_comp_const_smul (contDiff_Psi.of_le (by exact_mod_cast le_top)), iteratedDeriv_Psi]
  have hS0 : 0 < S := by linarith
  have hSi : ‖S⁻¹ ^ k‖ ≤ 1 := by
    rw [norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hS0]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS)
  calc ‖S⁻¹ ^ k • iteratedDeriv k Phi ((S⁻¹ * x : ℝ) : ℂ)‖
      = ‖S⁻¹ ^ k‖ * ‖iteratedDeriv k Phi ((S⁻¹ * x : ℝ) : ℂ)‖ := norm_smul _ _
    _ ≤ 1 * (k.factorial * 4 ^ k) :=
        mul_le_mul hSi (norm_iteratedDeriv_Phi_le k _) (norm_nonneg _) zero_le_one
    _ = k.factorial * 4 ^ k := one_mul _

/-- iterated derivatives commute with the real embedding -/
theorem iteratedDeriv_ofReal_comp {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (k : ℕ) :
    iteratedDeriv k (fun x => ((f x : ℝ) : ℂ)) = fun x => ((iteratedDeriv k f x : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have hd : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
      rw [iteratedDeriv_succ]
      exact ((hf.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) x).hasDerivAt
    exact hd.ofReal_comp.deriv

theorem norm_iteratedDeriv_chiL_le {χ : ℝ → ℝ} {C : ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hG : NlsGge.InfiniteVolume.Analysis.GevreyBound (3 / 2) C χ) {L : ℝ} (hL : 1 ≤ L) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun x => ((χ (x / L) : ℝ) : ℂ)) x‖ ≤ C ^ (k + 1) * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hfun : (fun x => ((χ (x / L) : ℝ) : ℂ)) = fun x => (fun y => ((χ y : ℝ) : ℂ)) (L⁻¹ * x) := by
    funext x; rw [div_eq_inv_mul]
  have hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ((χ y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ
  rw [hfun, iteratedDeriv_comp_const_smul (hχc.of_le (by exact_mod_cast le_top)), iteratedDeriv_ofReal_comp hχ]
  have hLi : ‖L⁻¹ ^ k‖ ≤ 1 := by
    rw [norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hL0]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL)
  have hb := hG k (L⁻¹ * x)
  calc ‖L⁻¹ ^ k • ((iteratedDeriv k χ (L⁻¹ * x) : ℝ) : ℂ)‖
      = ‖L⁻¹ ^ k‖ * |iteratedDeriv k χ (L⁻¹ * x)| := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs (iteratedDeriv k χ (L⁻¹ * x))]
    _ ≤ 1 * (C ^ (k + 1) * (k.factorial : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul hLi hb (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- the derivative majorant of the cutoff `a_S χ(·/L)` -/
def cutG (C : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * (m.factorial * 4 ^ m) *
    (C ^ (k - m + 1) * ((k - m).factorial : ℝ) ^ (3 / 2 : ℝ))

theorem norm_iteratedDeriv_cutoff_le {χ : ℝ → ℝ} {C : ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hG : NlsGge.InfiniteVolume.Analysis.GevreyBound (3 / 2) C χ) {S L : ℝ} (hS : 1 ≤ S) (hL : 1 ≤ L)
    (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / L) : ℝ) : ℂ)) x‖ ≤ cutG C k := by
  have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ((weightS S x : ℝ) : ℂ)) := by
    have : (fun x => ((weightS S x : ℝ) : ℂ)) = fun x => Psi (S⁻¹ * x) := funext (weightS_eq_Psi S)
    rw [this]; exact contDiff_Psi.comp (contDiff_const.mul contDiff_id)
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ((χ (x / L) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hχ.comp (contDiff_id.div_const L))
  rw [show (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / L) : ℝ) : ℂ)) =
      (fun x => ((weightS S x : ℝ) : ℂ)) * (fun x => ((χ (x / L) : ℝ) : ℂ)) from rfl,
    iteratedDeriv_mul (hw.of_le (by exact_mod_cast le_top)).contDiffAt
      (hc.of_le (by exact_mod_cast le_top)).contDiffAt]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  gcongr
  · exact norm_iteratedDeriv_weightS_le hS m x
  · exact norm_iteratedDeriv_chiL_le hχ hG hL (k - m) x

theorem cutG_div_le {C : ℝ} (hC : 1 ≤ C) (k : ℕ) :
    cutG C k / (k.factorial : ℝ) ^ 2 ≤ (k + 1) * C * (4 * C) ^ k / Real.sqrt k.factorial := by
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hsk : 0 < Real.sqrt k.factorial := Real.sqrt_pos.mpr hk
  rw [cutG, Finset.sum_div]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      (k.choose m : ℝ) * (m.factorial * 4 ^ m) * (C ^ (k - m + 1) * ((k - m).factorial : ℝ) ^ (3 / 2 : ℝ)) /
        (k.factorial : ℝ) ^ 2 ≤ C * (4 * C) ^ k / Real.sqrt k.factorial := by
    intro m hm
    have hmk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hfm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hfr : (0 : ℝ) < (k - m).factorial := by exact_mod_cast Nat.factorial_pos (k - m)
    have hch : (k.choose m : ℝ) * m.factorial * (k - m).factorial = k.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
    -- `(r!)^{3/2} = r! √(r!)` and `√(r!) ≤ √(k!)`
    have h32 : ((k - m).factorial : ℝ) ^ (3 / 2 : ℝ) = (k - m).factorial * Real.sqrt (k - m).factorial := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hfr, Real.rpow_one, Real.sqrt_eq_rpow]
    have hle : Real.sqrt (k - m).factorial ≤ Real.sqrt k.factorial :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_le (Nat.sub_le k m))
    have hpow : (4 : ℝ) ^ m * C ^ (k - m + 1) ≤ C * (4 * C) ^ k := by
      have h1 : (4 : ℝ) ^ m ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hmk
      have h2 : C ^ (k - m) ≤ C ^ k := pow_le_pow_right₀ hC (Nat.sub_le k m)
      have hC0 : 0 ≤ C := le_trans zero_le_one hC
      have h3 : (4 : ℝ) ^ m * C ^ (k - m) ≤ 4 ^ k * C ^ k :=
        mul_le_mul h1 h2 (pow_nonneg hC0 _) (pow_nonneg (by norm_num) _)
      have h4 := mul_le_mul_of_nonneg_right h3 hC0
      rw [pow_succ, mul_pow]
      linarith
    rw [h32, div_le_div_iff₀ (by positivity) hsk]
    have hsq : Real.sqrt k.factorial * Real.sqrt k.factorial = k.factorial := Real.mul_self_sqrt hk.le
    calc (k.choose m : ℝ) * (m.factorial * 4 ^ m) * (C ^ (k - m + 1) * ((k - m).factorial *
          Real.sqrt (k - m).factorial)) * Real.sqrt k.factorial
        = ((k.choose m : ℝ) * m.factorial * (k - m).factorial) * (4 ^ m * C ^ (k - m + 1)) *
            (Real.sqrt (k - m).factorial * Real.sqrt k.factorial) := by ring
      _ ≤ (k.factorial : ℝ) * (C * (4 * C) ^ k) * (Real.sqrt k.factorial * Real.sqrt k.factorial) := by
          rw [hch]
          gcongr
      _ = C * (4 * C) ^ k * (k.factorial : ℝ) ^ 2 := by rw [hsq]; ring
  calc ∑ m ∈ Finset.range (k + 1), _ ≤ ∑ m ∈ Finset.range (k + 1), C * (4 * C) ^ k / Real.sqrt k.factorial :=
        Finset.sum_le_sum hterm
    _ = (k + 1) * C * (4 * C) ^ k / Real.sqrt k.factorial := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- `D^k/√(k!) ≤ e^{2D²} 2^{-k}` -/
theorem pow_div_sqrt_factorial_le {D : ℝ} (hD : 0 ≤ D) (k : ℕ) :
    D ^ k / Real.sqrt k.factorial ≤ Real.exp (2 * D ^ 2) * (1 / 2) ^ k := by
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hsk : 0 < Real.sqrt k.factorial := Real.sqrt_pos.mpr hk
  have h := Real.pow_div_factorial_le_exp (x := 4 * D ^ 2) (by positivity) k
  -- `((2D)^k)² / k! ≤ e^{4D²}`
  have h2 : ((2 * D) ^ k) ^ 2 ≤ Real.exp (4 * D ^ 2) * k.factorial := by
    rw [div_le_iff₀ hk] at h
    calc ((2 * D) ^ k) ^ 2 = (4 * D ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; ring
      _ ≤ _ := h
  have h3 : (2 * D) ^ k ≤ Real.exp (2 * D ^ 2) * Real.sqrt k.factorial := by
    have he : Real.exp (4 * D ^ 2) = Real.exp (2 * D ^ 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [he] at h2
    have := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at this
    exact this
  rw [div_le_iff₀ hsk]
  calc D ^ k = (2 * D) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; ring_nf
    _ ≤ Real.exp (2 * D ^ 2) * Real.sqrt k.factorial * (1 / 2) ^ k :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

theorem summable_cutG {C : ℝ} (hC : 1 ≤ C) : Summable fun k => cutG C k / (k.factorial : ℝ) ^ 2 := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have hmaj : Summable fun k : ℕ => ((k : ℝ) + 1) * C * (Real.exp (2 * (4 * C) ^ 2) * (1 / 2) ^ k) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
    have h0 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have := (h1.add h0).mul_left (C * Real.exp (2 * (4 * C) ^ 2))
    refine this.congr fun k => ?_
    simp only [pow_one]; ring
  refine hmaj.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · unfold cutG
    refine div_nonneg (Finset.sum_nonneg fun m _ => ?_) (by positivity)
    have : 0 ≤ C ^ (k - m + 1) := pow_nonneg hC0 _
    positivity
  · refine (cutG_div_le hC k).trans ?_
    have hb := pow_div_sqrt_factorial_le (D := 4 * C) (by positivity) k
    calc ((k : ℝ) + 1) * C * (4 * C) ^ k / Real.sqrt k.factorial
        = ((k : ℝ) + 1) * C * ((4 * C) ^ k / Real.sqrt k.factorial) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-- **the cutoff constant**: uniform derivative majorants with `Σ G_k/(k!)² < ∞` -/
theorem cutoff_constant {χ : ℝ → ℝ} (hχ : NlsGge.InfiniteVolume.Analysis.IsGevrey (3 / 2) χ) :
    ∃ G : ℕ → ℝ, (∀ k, 0 ≤ G k) ∧ Summable (fun k => G k / (k.factorial : ℝ) ^ 2) ∧
      ∀ S L : ℝ, 1 ≤ S → 1 ≤ L → ∀ (k : ℕ) (x : ℝ),
        ‖iteratedDeriv k (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / L) : ℝ) : ℂ)) x‖ ≤ G k := by
  obtain ⟨hsm, C, hC, hGb⟩ := hχ
  refine ⟨cutG C, fun k => ?_, summable_cutG hC, fun S L hS hL k x =>
    norm_iteratedDeriv_cutoff_le hsm hGb hS hL k x⟩
  unfold cutG
  refine Finset.sum_nonneg fun m _ => ?_
  have : 0 ≤ C ^ (k - m + 1) := pow_nonneg (le_trans zero_le_one hC) _
  positivity

theorem cutoff_constant_sum {G : ℕ → ℝ} (hG0 : ∀ k, 0 ≤ G k)
    (hG : Summable (fun k => G k / (k.factorial : ℝ) ^ 2)) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    Summable (fun k => h ^ k * G k / (k.factorial : ℝ) ^ 2) ∧
      ∑' k, h ^ k * G k / (k.factorial : ℝ) ^ 2 ≤ ∑' k, G k / (k.factorial : ℝ) ^ 2 := by
  have hle : ∀ k, h ^ k * G k / (k.factorial : ℝ) ^ 2 ≤ G k / (k.factorial : ℝ) ^ 2 := fun k => by
    have hp : h ^ k ≤ 1 := pow_le_one₀ hh0 hh1
    have : 0 ≤ G k / (k.factorial : ℝ) ^ 2 := div_nonneg (hG0 k) (by positivity)
    rw [mul_div_assoc]
    exact mul_le_of_le_one_left this hp
  have hnn : ∀ k, 0 ≤ h ^ k * G k / (k.factorial : ℝ) ^ 2 := fun k => by
    have := hG0 k; positivity
  have hs := hG.of_nonneg_of_le hnn hle
  exact ⟨hs, hs.tsum_le_tsum hle hG⟩

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
