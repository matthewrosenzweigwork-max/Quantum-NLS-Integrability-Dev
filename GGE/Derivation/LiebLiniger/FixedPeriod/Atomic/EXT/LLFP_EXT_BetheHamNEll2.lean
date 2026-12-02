import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! LLFP-EXT-BETHE (support F1), layer 1: elementary `ℓ²(ι)` calculus for the Kato theory of the
N-particle Lieb–Liniger form.

* `Ell2 ι = ℓ²(ι, ℂ)` with explicit constructors `mkEll2`, the norm/inner product as `tsum`s.
* `mulCLM g C`: the bounded multiplication operator by a real sequence `|g| ≤ C`.
* `traceCLM φ s B`: for an equivalence `φ : R × ℤ ≃ ι` ("fibres" `n ↦ φ(r,n)`) and a real weight
  `s` with `∑_{n∈F} s(φ(r,n))² ≤ B` for every finite `F`, the bounded operator
  `ξ ↦ (r ↦ ∑'_n s(φ(r,n)) ξ(φ(r,n)))` from `ℓ²(ι)` to `ℓ²(R)` with norm `≤ √B`
  (Cauchy–Schwarz on each fibre, then Fubini over the fibres).
No hypothesis assumes any conclusion; every `tsum` is shown summable before it is used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace LiebLiniger.FixedPeriod.EXT.HamN

/-- The Hilbert space `ℓ²(ι, ℂ)`. -/
abbrev Ell2 (ι : Type*) := lp (fun _ : ι => ℂ) 2

section Ell2API
variable {ι : Type*}

theorem memEll2_iff (f : ι → ℂ) : Memℓp f 2 ↔ Summable fun i => ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

/-- Package a square summable sequence as an element of `ℓ²`. -/
def mkEll2 (f : ι → ℂ) (h : Summable fun i => ‖f i‖ ^ 2) : Ell2 ι :=
  ⟨f, (memEll2_iff f).2 h⟩

@[simp] theorem mkEll2_apply (f : ι → ℂ) (h : Summable fun i => ‖f i‖ ^ 2) (i : ι) :
    mkEll2 f h i = f i := rfl

theorem summable_sq_Ell2 (ξ : Ell2 ι) : Summable fun i => ‖ξ i‖ ^ 2 :=
  (memEll2_iff _).1 (lp.memℓp ξ)

theorem norm_sq_Ell2 (ξ : Ell2 ι) : ‖ξ‖ ^ 2 = ∑' i, ‖ξ i‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ξ
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this

theorem hasSum_inner_Ell2 (ξ η : Ell2 ι) : HasSum (fun i => conj (ξ i) * η i) ⟪ξ, η⟫_ℂ := by
  have := lp.hasSum_inner (𝕜 := ℂ) ξ η
  simpa only [RCLike.inner_apply, mul_comm] using this

theorem inner_Ell2 (ξ η : Ell2 ι) : ⟪ξ, η⟫_ℂ = ∑' i, conj (ξ i) * η i :=
  (hasSum_inner_Ell2 ξ η).tsum_eq.symm

theorem Ell2.ext' {ξ η : Ell2 ι} (h : ∀ i, ξ i = η i) : ξ = η := lp.ext (funext h)

theorem norm_le_of_sq_le {x : ℝ} {y C : ℝ} (hC : 0 ≤ C) (hy : 0 ≤ y) (h : x ^ 2 ≤ (C * y) ^ 2)
    (hx : 0 ≤ x) : x ≤ C * y :=
  (pow_le_pow_iff_left₀ hx (mul_nonneg hC hy) two_ne_zero).1 h

/-- Multiplication by a real sequence bounded by `C`, as a map of `ℓ²`. -/
def mulEll2 (g : ι → ℝ) (C : ℝ) (hg : ∀ i, |g i| ≤ C) (ξ : Ell2 ι) : Ell2 ι :=
  mkEll2 (fun i => (g i : ℂ) * ξ i) (by
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      ((summable_sq_Ell2 ξ).mul_left (C ^ 2))
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hg i) 2) (sq_nonneg _))

theorem norm_sq_mulEll2_le (g : ι → ℝ) (C : ℝ) (hg : ∀ i, |g i| ≤ C) (ξ : Ell2 ι) :
    ‖mulEll2 g C hg ξ‖ ^ 2 ≤ (C * ‖ξ‖) ^ 2 := by
  rw [norm_sq_Ell2, mul_pow, norm_sq_Ell2]
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i => ?_) ?_ ((summable_sq_Ell2 ξ).mul_left (C ^ 2))
  · simp only [mulEll2, mkEll2_apply]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hg i) 2) (sq_nonneg _)
  · exact summable_sq_Ell2 _

/-- The bounded multiplication operator by a real sequence `g`, `|g| ≤ C`. -/
def mulCLM (g : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ i, |g i| ≤ C) : Ell2 ι →L[ℂ] Ell2 ι :=
  LinearMap.mkContinuous
    { toFun := mulEll2 g C hg
      map_add' := fun ξ η => Ell2.ext' fun i => by
        simp only [mulEll2, mkEll2_apply, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun a ξ => Ell2.ext' fun i => by
        simp only [mulEll2, mkEll2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
    C (fun ξ => norm_le_of_sq_le hC (norm_nonneg _) (norm_sq_mulEll2_le g C hg ξ) (norm_nonneg _))

@[simp] theorem mulCLM_apply (g : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ i, |g i| ≤ C)
    (ξ : Ell2 ι) (i : ι) : mulCLM g C hC hg ξ i = (g i : ℂ) * ξ i := rfl

end Ell2API

section Fibres
variable {ι R : Type*}

/-- Fubini over the fibres of an equivalence `φ : R × ℤ ≃ ι`. -/
theorem summable_fibre (φ : R × ℤ ≃ ι) {g : ι → ℝ} (hg : Summable g) :
    (∀ r, Summable fun n : ℤ => g (φ (r, n))) ∧
      Summable (fun r => ∑' n : ℤ, g (φ (r, n))) ∧
      ∑' r, ∑' n : ℤ, g (φ (r, n)) = ∑' i, g i := by
  have h : Summable (g ∘ φ) := (φ.summable_iff).2 hg
  refine ⟨fun r => h.prod_factor r, h.prod, ?_⟩
  calc ∑' r, ∑' n : ℤ, g (φ (r, n)) = ∑' p : R × ℤ, (g ∘ φ) p := h.tsum_prod.symm
    _ = ∑' i, g i := φ.tsum_eq g

/-- Cauchy–Schwarz for a `tsum` with a uniform bound on the finite partial sums of the squares of
the weights. -/
theorem fibre_cs {α : Type*} (s : α → ℝ) (x : α → ℝ) (hx0 : ∀ a, 0 ≤ x a)
    {B S : ℝ} (hs : ∀ F : Finset α, ∑ a ∈ F, s a ^ 2 ≤ B)
    (hx : ∀ F : Finset α, ∑ a ∈ F, x a ^ 2 ≤ S) :
    Summable (fun a => |s a| * x a) ∧ (∑' a, |s a| * x a) ^ 2 ≤ B * S := by
  have hB0 : 0 ≤ B := le_trans (by simp) (hs ∅)
  have hS0 : 0 ≤ S := le_trans (by simp) (hx ∅)
  have key : ∀ F : Finset α, (∑ a ∈ F, |s a| * x a) ^ 2 ≤ B * S := by
    intro F
    calc (∑ a ∈ F, |s a| * x a) ^ 2 ≤ (∑ a ∈ F, |s a| ^ 2) * ∑ a ∈ F, x a ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq F _ _
      _ ≤ B * S := by
          simp only [sq_abs]
          exact mul_le_mul (hs F) (hx F) (Finset.sum_nonneg fun a _ => sq_nonneg _) hB0
  have hle : ∀ F : Finset α, ∑ a ∈ F, |s a| * x a ≤ Real.sqrt (B * S) := fun F =>
    Real.le_sqrt_of_sq_le (key F)
  have hsum : Summable (fun a => |s a| * x a) :=
    summable_of_sum_le (fun a => mul_nonneg (abs_nonneg _) (hx0 a)) hle
  refine ⟨hsum, ?_⟩
  have h1 : ∑' a, |s a| * x a ≤ Real.sqrt (B * S) := hsum.tsum_le_of_sum_le hle
  have h0 : 0 ≤ ∑' a, |s a| * x a := tsum_nonneg fun a => mul_nonneg (abs_nonneg _) (hx0 a)
  calc (∑' a, |s a| * x a) ^ 2 ≤ Real.sqrt (B * S) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = B * S := Real.sq_sqrt (mul_nonneg hB0 hS0)

variable (φ : R × ℤ ≃ ι) (s : ι → ℝ) {B : ℝ}

/-- The fibre trace `r ↦ ∑'_n s(φ(r,n)) ξ(φ(r,n))`. -/
def trFun (ξ : ι → ℂ) (r : R) : ℂ := ∑' n : ℤ, (s (φ (r, n)) : ℂ) * ξ (φ (r, n))

variable (hB : ∀ r (F : Finset ℤ), ∑ n ∈ F, s (φ (r, n)) ^ 2 ≤ B)
include hB

theorem trFun_summable (ξ : Ell2 ι) (r : R) :
    Summable fun n : ℤ => ‖(s (φ (r, n)) : ℂ) * ξ (φ (r, n))‖ := by
  have hsq := summable_sq_Ell2 ξ
  obtain ⟨hf, -, -⟩ := summable_fibre φ hsq
  have := (fibre_cs (fun n : ℤ => s (φ (r, n))) (fun n : ℤ => ‖ξ (φ (r, n))‖)
    (fun _ => norm_nonneg _) (hB r) (S := ∑' n : ℤ, ‖ξ (φ (r, n))‖ ^ 2) (fun F => (hf r).sum_le_tsum F
      (fun _ _ => sq_nonneg _))).1
  refine this.congr fun n => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem norm_sq_trFun_le (ξ : Ell2 ι) (r : R) :
    ‖trFun φ s ξ r‖ ^ 2 ≤ B * ∑' n : ℤ, ‖ξ (φ (r, n))‖ ^ 2 := by
  have hsq := summable_sq_Ell2 ξ
  obtain ⟨hf, -, -⟩ := summable_fibre φ hsq
  have hcs := (fibre_cs (fun n : ℤ => s (φ (r, n))) (fun n : ℤ => ‖ξ (φ (r, n))‖)
    (fun _ => norm_nonneg _) (hB r) (S := ∑' n : ℤ, ‖ξ (φ (r, n))‖ ^ 2) (fun F => (hf r).sum_le_tsum F
      (fun _ _ => sq_nonneg _))).2
  have hnorm : ‖trFun φ s ξ r‖ ≤ ∑' n : ℤ, |s (φ (r, n))| * ‖ξ (φ (r, n))‖ := by
    unfold trFun
    refine (norm_tsum_le_tsum_norm (trFun_summable φ s hB ξ r)).trans (le_of_eq ?_)
    refine tsum_congr fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

theorem trFun_add (ξ η : Ell2 ι) (r : R) :
    trFun φ s (ξ + η) r = trFun φ s ξ r + trFun φ s η r := by
  unfold trFun
  rw [← Summable.tsum_add]
  · exact tsum_congr fun n => by simp [mul_add]
  · exact (trFun_summable φ s hB ξ r).of_norm
  · exact (trFun_summable φ s hB η r).of_norm

theorem trFun_smul (a : ℂ) (ξ : Ell2 ι) (r : R) :
    trFun φ s (a • ξ) r = a * trFun φ s ξ r := by
  unfold trFun
  rw [← tsum_mul_left]
  exact tsum_congr fun n => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem summable_sq_trFun (ξ : Ell2 ι) : Summable fun r => ‖trFun φ s ξ r‖ ^ 2 := by
  have hsq := summable_sq_Ell2 ξ
  obtain ⟨hf, hr, he⟩ := summable_fibre φ hsq
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => norm_sq_trFun_le φ s hB ξ r)
    (hr.mul_left B)

theorem tsum_sq_trFun_le (ξ : Ell2 ι) :
    ∑' r, ‖trFun φ s ξ r‖ ^ 2 ≤ B * ‖ξ‖ ^ 2 := by
  have hsq := summable_sq_Ell2 ξ
  obtain ⟨hf, hr, he⟩ := summable_fibre φ hsq
  rw [norm_sq_Ell2, ← he, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun r => norm_sq_trFun_le φ s hB ξ r)
    (summable_sq_trFun φ s hB ξ) (hr.mul_left B)

variable (hB0 : 0 ≤ B)

/-- The fibre trace as a map of `ℓ²`. -/
def traceEll2 (ξ : Ell2 ι) : Ell2 R := mkEll2 (trFun φ s ξ) (summable_sq_trFun φ s hB ξ)

include hB0 in
theorem norm_sq_traceEll2_le (ξ : Ell2 ι) : ‖traceEll2 φ s hB ξ‖ ^ 2 ≤ (Real.sqrt B * ‖ξ‖) ^ 2 := by
  rw [norm_sq_Ell2, mul_pow, Real.sq_sqrt hB0]
  exact tsum_sq_trFun_le φ s hB ξ

include hB0 in
/-- The bounded fibre-trace operator `ℓ²(ι) → ℓ²(R)`, of norm at most `√B`. -/
def traceCLM : Ell2 ι →L[ℂ] Ell2 R :=
  LinearMap.mkContinuous
    { toFun := traceEll2 φ s hB
      map_add' := fun ξ η => Ell2.ext' fun r => by
        simp only [traceEll2, mkEll2_apply, lp.coeFn_add, Pi.add_apply]
        exact trFun_add φ s hB ξ η r
      map_smul' := fun a ξ => Ell2.ext' fun r => by
        simp only [traceEll2, mkEll2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        exact trFun_smul φ s hB a ξ r }
    (Real.sqrt B) (fun ξ => norm_le_of_sq_le (Real.sqrt_nonneg _) (norm_nonneg _)
      (norm_sq_traceEll2_le φ s hB hB0 ξ) (norm_nonneg _))

include hB0 in
theorem norm_sq_traceCLM_le (ξ : Ell2 ι) : ‖traceCLM φ s hB hB0 ξ‖ ^ 2 ≤ B * ‖ξ‖ ^ 2 := by
  have h : ‖traceCLM φ s hB hB0 ξ‖ ^ 2 = ‖traceEll2 φ s hB ξ‖ ^ 2 := rfl
  rw [h, norm_sq_Ell2]
  exact tsum_sq_trFun_le φ s hB ξ

@[simp] theorem traceCLM_apply (ξ : Ell2 ι) (r : R) :
    traceCLM φ s hB hB0 ξ r = ∑' n : ℤ, (s (φ (r, n)) : ℂ) * ξ (φ (r, n)) := rfl

end Fibres

end LiebLiniger.FixedPeriod.EXT.HamN
