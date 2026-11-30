import NlsGge.InfiniteVolume.Hierarchy.LocalizationCommutator

/-! CP7 HI-14 (static): sup-norm derivative bounds (`DB`) for products and for the application of a real-linear matrix
coefficient to a field: `x ↦ C(x)(z(x))`, via `C(x) w = c₁(x) Re w + c₂(x) Im w`, `c₁ = C(·)1`, `c₂ = C(·)i`. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

/-- `‖φ^{(i)}‖_∞ ≤ B i` for `i ≤ k` -/
def DB (k : ℕ) (B : ℕ → ℝ) (φ : ℝ → ℂ) : Prop := ∀ i, i ≤ k → ∀ x, ‖iteratedDeriv i φ x‖ ≤ B i

theorem DB_mul {k : ℕ} {B B' : ℕ → ℝ} {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hB : DB k B φ) (hB' : DB k B' ψ) :
    DB k (fun p => ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * B i * B' (p - i)) (fun x => φ x * ψ x) := by
  intro p hp x
  have hm := iteratedDeriv_mul (n := p) (x := x) (f := φ) (g := ψ)
    (hφ.contDiffAt.of_le (by exact_mod_cast le_top)) (hψ.contDiffAt.of_le (by exact_mod_cast le_top))
  have hm' : iteratedDeriv p (fun y => φ y * ψ y) x = ∑ i ∈ Finset.range (p + 1),
      (p.choose i : ℂ) * iteratedDeriv i φ x * iteratedDeriv (p - i) ψ x := hm
  rw [hm']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [norm_mul, norm_mul]
  have : ‖(p.choose i : ℂ)‖ = (p.choose i : ℝ) := by simp
  rw [this]
  have e1 := hB i (hip.trans hp) x
  have e2 := hB' (p - i) (Nat.sub_le _ _ |>.trans hp) x
  have hB0 : 0 ≤ B i := (norm_nonneg _).trans e1
  calc (p.choose i : ℝ) * ‖iteratedDeriv i φ x‖ * ‖iteratedDeriv (p - i) ψ x‖
      ≤ (p.choose i : ℝ) * B i * B' (p - i) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)) e2 (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) hB0)

theorem DB_re {k : ℕ} {B : ℕ → ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hB : DB k B φ) :
    DB k B (fun x => (((φ x).re : ℝ) : ℂ)) := by
  intro i hi x
  have hΛ : ∃ Λ : ℂ →L[ℝ] ℂ, ∀ z, Λ z = (((z).re : ℝ) : ℂ) ∧ ‖Λ‖ ≤ 1 :=
    ⟨Complex.ofRealCLM.comp Complex.reCLM, fun z => ⟨by simp, by
      refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_)
      simp [Complex.abs_re_le_norm]⟩⟩
  obtain ⟨Λ, hΛ⟩ := hΛ
  have e : (fun x => (((φ x).re : ℝ) : ℂ)) = fun x => Λ (φ x) := funext fun y => ((hΛ (φ y)).1).symm
  rw [e, iteratedDeriv_clm_comp Λ i φ hφ x]
  calc _ ≤ ‖Λ‖ * ‖iteratedDeriv i φ x‖ := Λ.le_opNorm _
    _ ≤ 1 * B i := mul_le_mul (hΛ 0).2 (hB i hi x) (norm_nonneg _) zero_le_one
    _ = B i := one_mul _

theorem DB_im {k : ℕ} {B : ℕ → ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hB : DB k B φ) :
    DB k B (fun x => (((φ x).im : ℝ) : ℂ)) := by
  intro i hi x
  have hΛ : ∃ Λ : ℂ →L[ℝ] ℂ, (∀ z, Λ z = (((z).im : ℝ) : ℂ)) ∧ ‖Λ‖ ≤ 1 :=
    ⟨Complex.ofRealCLM.comp Complex.imCLM, fun z => by simp, by
      refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_)
      simp [Complex.abs_im_le_norm]⟩
  obtain ⟨Λ, hΛ1, hΛ2⟩ := hΛ
  have e : (fun x => (((φ x).im : ℝ) : ℂ)) = fun x => Λ (φ x) := funext fun y => (hΛ1 (φ y)).symm
  rw [e, iteratedDeriv_clm_comp Λ i φ hφ x]
  calc _ ≤ ‖Λ‖ * ‖iteratedDeriv i φ x‖ := Λ.le_opNorm _
    _ ≤ 1 * B i := mul_le_mul hΛ2 (hB i hi x) (norm_nonneg _) zero_le_one
    _ = B i := one_mul _

#print axioms DB_mul

theorem DB_add {k : ℕ} {B B' : ℕ → ℝ} {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hB : DB k B φ) (hB' : DB k B' ψ) : DB k (fun p => B p + B' p) (fun x => φ x + ψ x) := by
  intro i hi x
  have := iteratedDeriv_add (n := i) (x := x) (f := φ) (g := ψ)
    (hφ.contDiffAt.of_le (by exact_mod_cast le_top)) (hψ.contDiffAt.of_le (by exact_mod_cast le_top))
  have h' : iteratedDeriv i (fun y => φ y + ψ y) x = iteratedDeriv i φ x + iteratedDeriv i ψ x := this
  rw [h']
  exact (norm_add_le _ _).trans (add_le_add (hB i hi x) (hB' i hi x))

theorem DB_eval_vec {k : ℕ} {K : ℕ → ℝ} {Cf : ℝ → ℂ →L[ℝ] ℂ} (hC : ContDiff ℝ ∞ Cf) (v : ℂ)
    (hK : ∀ i, i ≤ k → ∀ x, ‖iteratedDeriv i Cf x‖ ≤ K i) :
    DB k (fun i => K i * ‖v‖) (fun x => Cf x v) := by
  intro i hi x
  have e := iteratedDeriv_clm_comp (ContinuousLinearMap.apply ℝ ℂ v) i Cf hC x
  have e' : iteratedDeriv i (fun x => Cf x v) x = (iteratedDeriv i Cf x) v := by simpa using e
  rw [e']
  exact ((iteratedDeriv i Cf x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hK i hi x) (norm_nonneg _))

/-- **derivative bounds for `x ↦ C(x)(z(x))`** with `C` a smooth real-linear matrix coefficient: via `C w = c₁ Re w + c₂ Im w` -/
theorem DB_clm_apply {k : ℕ} {K Z : ℕ → ℝ} {Cf : ℝ → ℂ →L[ℝ] ℂ} {z : ℝ → ℂ} (hC : ContDiff ℝ ∞ Cf)
    (hz : ContDiff ℝ ∞ z) (hK : ∀ i, i ≤ k → ∀ x, ‖iteratedDeriv i Cf x‖ ≤ K i) (hZ : DB k Z z) :
    DB k (fun p => (∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * (K i * ‖(1 : ℂ)‖) * Z (p - i)) +
        ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * (K i * ‖(Complex.I : ℂ)‖) * Z (p - i))
      (fun x => Cf x (z x)) := by
  have hc1 : ContDiff ℝ ∞ (fun x => Cf x 1) := by
    have := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp hC
    exact this
  have hc2 : ContDiff ℝ ∞ (fun x => Cf x Complex.I) := by
    have := (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp hC
    exact this
  have hre : ContDiff ℝ ∞ (fun x => (((z x).re : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp
    (Complex.reCLM.contDiff.comp hz)
  have him : ContDiff ℝ ∞ (fun x => (((z x).im : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp
    (Complex.imCLM.contDiff.comp hz)
  have p1 := DB_mul hc1 hre (DB_eval_vec hC 1 hK) (DB_re hz hZ)
  have p2 := DB_mul hc2 him (DB_eval_vec hC Complex.I hK) (DB_im hz hZ)
  have hs := DB_add (hc1.mul hre) (hc2.mul him) p1 p2
  have e : (fun x => Cf x (z x)) = fun x => Cf x 1 * (((z x).re : ℝ) : ℂ) + Cf x Complex.I * (((z x).im : ℝ) : ℂ) := by
    funext x
    have hz' : z x = ((z x).re : ℝ) • (1 : ℂ) + ((z x).im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz']
    rw [map_add, map_smul, map_smul]
    simp [Complex.real_smul]
    ring
  rw [e]
  exact hs

#print axioms DB_clm_apply

end NlsGge.InfiniteVolume.Hierarchy
