import Mathlib

/-!
# IN-GEVREY-CUTOFF (CP7, spec `sections/02a_signed_foundations.tex`, thm:IN-GEVREY-CUTOFF)

`NlsGge.InfiniteVolume.Analysis.compact_gevrey_cutoffs`: for every order `σ > 1` there are
compact Gevrey cutoffs (`χ = 1` on `I`, support in `interior J`, `0 ≤ χ ≤ 1`) and nonnegative
compact Gevrey mollifiers of integral one with support inside any interval `(a,b)`; for `p > 2` an
order `1 < σ < p/2` exists.

Proof route (source proof, with one recorded simplification): `f(x) = exp(-(x^k)⁻¹)` for `x > 0`
with an *integer* `k ≥ 1/(σ-1)` (so `1 + 1/k ≤ σ`; the factorial bound at order `1+1/k` implies the
bound at order `σ`); Cauchy estimates on discs of radius `εx` (Mathlib
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`) give the Gevrey bound and flatness at
`0`, hence `C^∞`; then Leibniz (`IsGevrey.mul`), affine changes, a primitive `step`, plateaus
`step · step`, finite unions `1 - ∏(1 - χᵢ)` via `IsCompact.induction_on` for general `I ⋐ J`,
and normalised bumps for the mollifiers.
-/

set_option autoImplicit false
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Analysis

/-- `f` is Gevrey of order `σ` with constant `C`:
`‖f^{(n)}‖_∞ ≤ C^{n+1} (n!)^σ` for every `n ≥ 0` (pointwise form of the sup bound; `n!` real power). -/
def GevreyBound (σ C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n f x| ≤ C ^ (n + 1) * ((n.factorial : ℝ) ^ σ)

/-- smooth and Gevrey of order `σ` with some constant `C ≥ 1` -/
def IsGevrey (σ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C f

theorem one_le_fact_rpow (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) : (1 : ℝ) ≤ (n.factorial : ℝ) ^ σ :=
  Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)) hσ

theorem GevreyBound.mono_const {σ C C' : ℝ} {f : ℝ → ℝ} (h : GevreyBound σ C f)
    (hC : 0 ≤ C) (hCC' : C ≤ C') : GevreyBound σ C' f := by
  intro n x
  refine (h n x).trans ?_
  have : C ^ (n + 1) ≤ C' ^ (n + 1) := pow_le_pow_left₀ hC hCC' _
  exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem IsGevrey.mono_order {σ σ' : ℝ} {f : ℝ → ℝ} (h : IsGevrey σ f) (hσ : σ ≤ σ') :
    IsGevrey σ' f := by
  obtain ⟨hf, C, hC, hb⟩ := h
  refine ⟨hf, C, hC, fun n x => (hb n x).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)) hσ

theorem IsGevrey.const {σ : ℝ} (hσ : 0 ≤ σ) (c : ℝ) : IsGevrey σ (fun _ => c) := by
  refine ⟨contDiff_const, max 1 |c|, le_max_left _ _, fun n x => ?_⟩
  rw [iteratedDeriv_const]
  have h1 := one_le_fact_rpow n hσ
  have hM : 1 ≤ max 1 |c| := le_max_left _ _
  split_ifs with h
  · subst h
    simp only [Nat.factorial_zero, Nat.cast_one, Real.one_rpow, mul_one, zero_add, pow_one]
    exact le_max_right (1 : ℝ) |c|
  · simp only [abs_zero]
    positivity

theorem IsGevrey.add {σ : ℝ} (hσ : 0 ≤ σ) {f g : ℝ → ℝ} (hf : IsGevrey σ f) (hg : IsGevrey σ g) :
    IsGevrey σ (fun x => f x + g x) := by
  obtain ⟨hf1, C1, hC1, hfb⟩ := hf
  obtain ⟨hg1, C2, hC2, hgb⟩ := hg
  set C := max C1 C2 with hCdef
  have hC1' : 1 ≤ C := hC1.trans (le_max_left _ _)
  have hfb' := hfb.mono_const (by linarith) (le_max_left C1 C2)
  have hgb' := hgb.mono_const (by linarith) (le_max_right C1 C2)
  refine ⟨hf1.add hg1, 2 * C, by linarith, fun n x => ?_⟩
  have hsum : iteratedDeriv n (fun x => f x + g x) x = iteratedDeriv n f x + iteratedDeriv n g x :=
    iteratedDeriv_fun_add (hf1.contDiffAt.of_le (by exact_mod_cast le_top))
      (hg1.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [hsum]
  have h1 := hfb' n x
  have h2 := hgb' n x
  have hpow : C ^ (n + 1) ≤ (2 * C) ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hnn : 0 ≤ ((n.factorial : ℝ) ^ σ) := by positivity
  calc |iteratedDeriv n f x + iteratedDeriv n g x|
      ≤ |iteratedDeriv n f x| + |iteratedDeriv n g x| := abs_add_le _ _
    _ ≤ 2 * (C ^ (n + 1) * ((n.factorial : ℝ) ^ σ)) := by linarith
    _ ≤ (2 * C) ^ (n + 1) * ((n.factorial : ℝ) ^ σ) := by
      have : 2 * C ^ (n + 1) ≤ (2 * C) ^ (n + 1) := by
        calc 2 * C ^ (n + 1) = 2 ^ 1 * C ^ (n + 1) := by norm_num
          _ ≤ 2 ^ (n + 1) * C ^ (n + 1) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
          _ = (2 * C) ^ (n + 1) := (mul_pow 2 C (n + 1)).symm
      nlinarith

theorem IsGevrey.neg {σ : ℝ} {f : ℝ → ℝ} (hf : IsGevrey σ f) :
    IsGevrey σ (fun x => - f x) := by
  obtain ⟨hf1, C, hC, hb⟩ := hf
  refine ⟨hf1.neg, C, hC, fun n x => ?_⟩
  have : iteratedDeriv n (fun x => - f x) x = - iteratedDeriv n f x := by
    have := iteratedDeriv_const_smul_field (n := n) (x := x) (-1 : ℝ) f
    simpa using this
  rw [this, abs_neg]; exact hb n x


theorem IsGevrey.sub {σ : ℝ} (hσ : 0 ≤ σ) {f g : ℝ → ℝ} (hf : IsGevrey σ f) (hg : IsGevrey σ g) :
    IsGevrey σ (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hσ hg.neg

/-- the arithmetic core of Leibniz: `C(n,i) (i!)^σ ((n-i)!)^σ ≤ (n!)^σ` for `σ ≥ 1`. -/
theorem choose_mul_fact_rpow_le {σ : ℝ} (hσ : 1 ≤ σ) {n i : ℕ} (hi : i ≤ n) :
    (n.choose i : ℝ) * ((i.factorial : ℝ) ^ σ * ((n - i).factorial : ℝ) ^ σ)
      ≤ (n.factorial : ℝ) ^ σ := by
  have hc : (1 : ℝ) ≤ n.choose i := by exact_mod_cast Nat.choose_pos hi
  have hmul : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have h0 : (0 : ℝ) ≤ (i.factorial : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ ((n - i).factorial : ℝ) := Nat.cast_nonneg _
  calc (n.choose i : ℝ) * ((i.factorial : ℝ) ^ σ * ((n - i).factorial : ℝ) ^ σ)
      ≤ (n.choose i : ℝ) ^ σ * ((i.factorial : ℝ) ^ σ * ((n - i).factorial : ℝ) ^ σ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (n.choose i : ℝ) = (n.choose i : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n.choose i : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le hc hσ
    _ = ((n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ)) ^ σ := by
        rw [Real.mul_rpow (by positivity) h1, Real.mul_rpow (by positivity) h0]; ring
    _ = (n.factorial : ℝ) ^ σ := by rw [hmul]

theorem IsGevrey.mul {σ : ℝ} (hσ : 1 ≤ σ) {f g : ℝ → ℝ} (hf : IsGevrey σ f) (hg : IsGevrey σ g) :
    IsGevrey σ (fun x => f x * g x) := by
  obtain ⟨hf1, C1, hC1, hfb⟩ := hf
  obtain ⟨hg1, C2, hC2, hgb⟩ := hg
  set C := max C1 C2 with hCdef
  have hC1' : 1 ≤ C := hC1.trans (le_max_left _ _)
  have hfb' := hfb.mono_const (by linarith) (le_max_left C1 C2)
  have hgb' := hgb.mono_const (by linarith) (le_max_right C1 C2)
  refine ⟨hf1.mul hg1, 4 * C ^ 2, by nlinarith, fun n x => ?_⟩
  have h := norm_iteratedFDeriv_mul_le hf1 hg1 x (n := n) (by exact_mod_cast le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  refine h.trans ?_
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * |iteratedDeriv i f x| * |iteratedDeriv (n - i) g x|
        ≤ C ^ (n + 2) * ((n.factorial : ℝ) ^ σ) := by
    intro i hi
    have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    have a1 := hfb' i x
    have a2 := hgb' (n - i) x
    have key := choose_mul_fact_rpow_le hσ hi'
    have hCpow : C ^ (i + 1) * C ^ (n - i + 1) = C ^ (n + 2) := by
      rw [← pow_add]; congr 1; omega
    have e1 : |iteratedDeriv i f x| * |iteratedDeriv (n - i) g x|
        ≤ (C ^ (i + 1) * ((i.factorial : ℝ) ^ σ)) * (C ^ (n - i + 1) * (((n - i).factorial : ℝ) ^ σ)) :=
      mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have hnn : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
    calc (n.choose i : ℝ) * |iteratedDeriv i f x| * |iteratedDeriv (n - i) g x|
        = (n.choose i : ℝ) * (|iteratedDeriv i f x| * |iteratedDeriv (n - i) g x|) := by ring
      _ ≤ (n.choose i : ℝ) * ((C ^ (i + 1) * ((i.factorial : ℝ) ^ σ)) *
            (C ^ (n - i + 1) * (((n - i).factorial : ℝ) ^ σ))) :=
          mul_le_mul_of_nonneg_left e1 hnn
      _ = C ^ (n + 2) * ((n.choose i : ℝ) * ((i.factorial : ℝ) ^ σ * ((n - i).factorial : ℝ) ^ σ)) := by
          rw [← hCpow]; ring
      _ ≤ C ^ (n + 2) * ((n.factorial : ℝ) ^ σ) :=
          mul_le_mul_of_nonneg_left key (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) ^ σ := by positivity
  have h2C : 1 ≤ 2 * C := by linarith
  have e3 : ((n + 1 : ℕ) : ℝ) * C ^ (n + 2) ≤ (4 * C ^ 2) ^ (n + 1) := by
    calc ((n + 1 : ℕ) : ℝ) * C ^ (n + 2) ≤ 2 ^ n * C ^ (n + 2) :=
          mul_le_mul_of_nonneg_right hn1 (by positivity)
      _ ≤ (2 * C) ^ (n + 2) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ = (2 * C) ^ (n + 1) * (2 * C) := pow_succ _ _
      _ ≤ (2 * C) ^ (n + 1) * (2 * C) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ h2C (Nat.succ_pos n))
            (by positivity)
      _ = ((2 * C) ^ 2) ^ (n + 1) := by rw [← pow_add, ← two_mul, pow_mul]
      _ = (4 * C ^ 2) ^ (n + 1) := by congr 1; ring
  calc ((n + 1 : ℕ) : ℝ) * (C ^ (n + 2) * ((n.factorial : ℝ) ^ σ))
      = (((n + 1 : ℕ) : ℝ) * C ^ (n + 2)) * ((n.factorial : ℝ) ^ σ) := by ring
    _ ≤ (4 * C ^ 2) ^ (n + 1) * ((n.factorial : ℝ) ^ σ) :=
        mul_le_mul_of_nonneg_right e3 hfac


theorem iteratedDeriv_comp_affine (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a b x : ℝ) :
    iteratedDeriv n (fun x => f (a * x + b)) x = a ^ n * iteratedDeriv n f (a * x + b) := by
  have hcd : ContDiff ℝ (n : ℕ∞) (fun z => f (z + b)) :=
    (hf.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast le_top)
  have h2 := iteratedDeriv_comp_const_mul (f := fun z => f (z + b)) (n := n) hcd a
  have h1 : iteratedDeriv n (fun z => f (z + b)) = fun t => iteratedDeriv n f (t + b) :=
    iteratedDeriv_comp_add_const n f b
  have h3 := congrFun h2 x
  simp only [h1] at h3
  have : (fun x => f (a * x + b)) = fun x => (fun z => f (z + b)) (a * x) := rfl
  rw [this]; exact h3

theorem IsGevrey.comp_affine {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ} (hf : IsGevrey σ f) (a b : ℝ) :
    IsGevrey σ (fun x => f (a * x + b)) := by
  obtain ⟨hf1, C, hC, hb⟩ := hf
  have hM : 1 ≤ max 1 |a| := le_max_left _ _
  refine ⟨hf1.comp ((contDiff_const.mul contDiff_id).add contDiff_const),
    max 1 |a| * C, by nlinarith, fun n x => ?_⟩
  rw [iteratedDeriv_comp_affine n hf1 a b x, abs_mul, abs_pow]
  have h1 := hb n (a * x + b)
  have ha : |a| ^ n ≤ max 1 |a| ^ (n + 1) :=
    calc |a| ^ n ≤ max 1 |a| ^ n := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
      _ ≤ max 1 |a| ^ (n + 1) := pow_le_pow_right₀ hM (by omega)
  calc |a| ^ n * |iteratedDeriv n f (a * x + b)|
      ≤ max 1 |a| ^ (n + 1) * (C ^ (n + 1) * ((n.factorial : ℝ) ^ σ)) :=
        mul_le_mul ha h1 (abs_nonneg _) (by positivity)
    _ = (max 1 |a| * C) ^ (n + 1) * ((n.factorial : ℝ) ^ σ) := by rw [mul_pow]; ring

/-- A primitive of a Gevrey function that is bounded is Gevrey. -/
theorem IsGevrey.of_deriv {σ : ℝ} (hσ : 0 ≤ σ) {G g : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hd : deriv G = g) (B : ℝ) (hB : ∀ x, |G x| ≤ B) (hg : IsGevrey σ g) : IsGevrey σ G := by
  obtain ⟨hg1, C, hC, hb⟩ := hg
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set C' := max (max C B) 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  have hCC : C ≤ C' := (le_max_left _ _).trans (le_max_left _ _)
  have hBC : B ≤ C' := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨hG, C', hC1, fun n x => ?_⟩
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, Real.one_rpow, mul_one,
      zero_add, pow_one]
    exact (hB x).trans hBC
  | succ m =>
    rw [iteratedDeriv_succ', hd]
    have h1 := hb m x
    have hp : C ^ (m + 1) ≤ C' ^ (m + 1 + 1) :=
      calc C ^ (m + 1) ≤ C' ^ (m + 1) := pow_le_pow_left₀ (by linarith) hCC _
        _ ≤ C' ^ (m + 1 + 1) := pow_le_pow_right₀ hC1 (by omega)
    have hf : ((m.factorial : ℝ) ^ σ) ≤ (((m + 1).factorial : ℝ) ^ σ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ m)) hσ
    calc |iteratedDeriv m g x| ≤ C ^ (m + 1) * ((m.factorial : ℝ) ^ σ) := h1
      _ ≤ C' ^ (m + 1 + 1) * (((m + 1).factorial : ℝ) ^ σ) :=
        mul_le_mul hp hf (by positivity) (by positivity)


/-! ## Stage A: the flat function `exp (-(x^k)⁻¹)` and its Cauchy estimates -/

section FlatA

open Filter Topology Metric

/-- complex extension `z ↦ exp(-(z^k)⁻¹)` -/
noncomputable def gC (k : ℕ) (z : ℂ) : ℂ := Complex.exp (-((z ^ k)⁻¹))

/-- the right half plane -/
def rightHalf : Set ℂ := {z | 0 < z.re}

theorem isOpen_rightHalf : IsOpen rightHalf :=
  isOpen_lt continuous_const Complex.continuous_re

theorem ne_zero_of_mem_rightHalf {z : ℂ} (hz : z ∈ rightHalf) : z ≠ 0 := by
  intro h; rw [h] at hz; simp [rightHalf] at hz

theorem gC_differentiableOn (k : ℕ) : DifferentiableOn ℂ (gC k) rightHalf := by
  intro z hz
  have hz0 := ne_zero_of_mem_rightHalf hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold gC
  exact (((differentiableAt_id.pow k).inv (pow_ne_zero k hz0)).neg).cexp

theorem iteratedDeriv_gC_differentiableOn (k : ℕ) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n (gC k)) rightHalf := by
  induction n with
  | zero => simpa using gC_differentiableOn k
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ((ih.analyticOnNhd isOpen_rightHalf).deriv).differentiableOn

/-- the radius condition: `Re ((1+u)^{-k}) ≥ 1/2` for small `u`. -/
theorem exists_eps (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ u : ℂ, ‖u‖ ≤ ε → 1 / 2 ≤ (((1 + u) ^ k)⁻¹).re := by
  have hc : ContinuousAt (fun u : ℂ => (((1 + u) ^ k)⁻¹).re) 0 := by
    have h1 : ContinuousAt (fun u : ℂ => ((1 + u) ^ k)⁻¹) 0 := by
      refine ContinuousAt.inv₀ ?_ (by simp)
      exact (continuous_const.add continuous_id).pow k |>.continuousAt
    exact Complex.continuous_re.continuousAt.comp h1
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), 1 / 2 < (((1 + u) ^ k)⁻¹).re := by
    refine hc.eventually (lt_mem_nhds ?_)
    simp; norm_num
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min (δ / 2) (1 / 2), by positivity, by
    have := min_le_right (δ / 2) (1 / 2); linarith, fun u hu => ?_⟩
  refine (hδ' ?_).le
  rw [dist_zero_right]
  have := min_le_left (δ / 2) (1 / 2)
  linarith

theorem gC_sphere_bound (k : ℕ) {ε : ℝ} (hε : ∀ u : ℂ, ‖u‖ ≤ ε → 1 / 2 ≤ (((1 + u) ^ k)⁻¹).re)
    (hε0 : 0 < ε) {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z ∈ sphere (x : ℂ) (ε * x)) :
    ‖gC k z‖ ≤ Real.exp (-((x ^ k)⁻¹) / 2) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  set u : ℂ := (z - x) / x with hu
  have hnorm : ‖u‖ = ε := by
    have hs : ‖z - x‖ = ε * x := mem_sphere_iff_norm.mp hz
    rw [hu, norm_div, hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    field_simp
  have hz' : z = (x : ℂ) * (1 + u) := by rw [hu]; field_simp; ring
  have h1 := hε u hnorm.le
  unfold gC
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have : ((z ^ k)⁻¹) = (((x ^ k)⁻¹ : ℝ) : ℂ) * ((1 + u) ^ k)⁻¹ := by
    rw [hz', mul_pow]; push_cast; rw [mul_inv]
  rw [Complex.neg_re, this, Complex.re_ofReal_mul]
  have hpos : 0 < (x ^ k)⁻¹ := by positivity
  nlinarith

theorem gC_cauchy (k : ℕ) {ε : ℝ} (hε : ∀ u : ℂ, ‖u‖ ≤ ε → 1 / 2 ≤ (((1 + u) ^ k)⁻¹).re)
    (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖iteratedDeriv n (gC k) (x : ℂ)‖ ≤
      n.factorial * Real.exp (-((x ^ k)⁻¹) / 2) / (ε * x) ^ n := by
  have hR : 0 < ε * x := mul_pos hε0 hx
  have hsub : closedBall (x : ℂ) (ε * x) ⊆ rightHalf := by
    intro z hz
    have h1 : ‖z - x‖ ≤ ε * x := mem_closedBall_iff_norm.mp hz
    have h2 : |(z - x).re| ≤ ‖z - x‖ := Complex.abs_re_le_norm _
    have h3 : (z - x).re = z.re - x := by simp
    show 0 < z.re
    rw [h3] at h2
    have := (abs_le.mp h2).1
    nlinarith
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    ((gC_differentiableOn k).diffContOnCl_ball hsub)
    (fun z hz => gC_sphere_bound k hε hε0 hx hz)

end FlatA

section FlatE

open Filter Topology

theorem pow_mul_exp_le (k m : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ (k * m) * Real.exp (-(t ^ k) / 2) ≤ 2 ^ m * (m.factorial : ℝ) := by
  have hs : 0 ≤ t ^ k / 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp (t ^ k / 2) hs m
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h2 : (t ^ k / 2) ^ m ≤ (m.factorial : ℝ) * Real.exp (t ^ k / 2) := by
    rwa [div_le_iff₀ hfac, mul_comm] at h1
  have hexp : Real.exp (-(t ^ k) / 2) * Real.exp (t ^ k / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have h3 : t ^ (k * m) = 2 ^ m * (t ^ k / 2) ^ m := by
    rw [pow_mul, div_pow, ← mul_div_assoc]; field_simp
  rw [h3]
  calc 2 ^ m * (t ^ k / 2) ^ m * Real.exp (-(t ^ k) / 2)
      ≤ 2 ^ m * ((m.factorial : ℝ) * Real.exp (t ^ k / 2)) * Real.exp (-(t ^ k) / 2) := by
        gcongr
    _ = 2 ^ m * (m.factorial : ℝ) * (Real.exp (-(t ^ k) / 2) * Real.exp (t ^ k / 2)) := by ring
    _ = 2 ^ m * (m.factorial : ℝ) := by rw [hexp, mul_one]

theorem pow_le_one_add_pow {t : ℝ} (ht : 0 < t) {n N : ℕ} (h : n ≤ N) : t ^ n ≤ 1 + t ^ N := by
  rcases le_total t 1 with h1 | h1
  · have := pow_le_one₀ ht.le h1 (n := n)
    have : 0 ≤ t ^ N := by positivity
    linarith
  · have := pow_le_pow_right₀ h1 h
    have : (0:ℝ) ≤ 1 := zero_le_one
    linarith

theorem fact_pow_le_fact_mul (k m : ℕ) : (m.factorial) ^ k ≤ (k * m).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (m.factorial) ^ (k + 1) = (m.factorial) ^ k * m.factorial := pow_succ _ _
      _ ≤ (k * m).factorial * m.factorial := Nat.mul_le_mul_right _ ih
      _ ≤ ((k * m) + m).factorial := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
      _ = ((k + 1) * m).factorial := by rw [add_mul, one_mul]

theorem factorial_add_le (n k : ℕ) : (n + k).factorial ≤ n.factorial * (n + k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (n + (k + 1)).factorial = (n + k + 1) * (n + k).factorial := by
          rw [← add_assoc, Nat.factorial_succ]
      _ ≤ (n + k + 1) * (n.factorial * (n + k) ^ k) := Nat.mul_le_mul_left _ ih
      _ ≤ (n + k + 1) * (n.factorial * (n + k + 1) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k))
      _ = n.factorial * (n + (k + 1)) ^ (k + 1) := by
          rw [← add_assoc, pow_succ]; ring

/-- the key combinatorial estimate: `⌈n/k⌉! ≤ (k+1) 2^n (n!)^{1/k}`. -/
theorem ceil_fact_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((⌈(n : ℝ) / k⌉₊).factorial : ℝ) ≤
      (k + 1) * 2 ^ n * ((n.factorial : ℝ) ^ ((1 : ℝ) / k)) := by
  set m := ⌈(n : ℝ) / k⌉₊ with hm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : k * m < n + k := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) / k by positivity)
    rw [← hm] at this
    have h2 : (m : ℝ) * k < n + k := by
      have := mul_lt_mul_of_pos_right this hk0
      rw [add_mul, div_mul_cancel₀ _ hk0.ne'] at this
      linarith
    exact_mod_cast (by linarith : (k : ℝ) * m < n + k)
  have hnat : (m.factorial) ^ k ≤ n.factorial * ((k + 1) * 2 ^ n) ^ k := by
    calc (m.factorial) ^ k ≤ (k * m).factorial := fact_pow_le_fact_mul k m
      _ ≤ (n + k).factorial := Nat.factorial_le (by omega)
      _ ≤ n.factorial * (n + k) ^ k := factorial_add_le n k
      _ ≤ n.factorial * ((k + 1) * 2 ^ n) ^ k := by
          gcongr
          have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
          nlinarith
  have hreal : ((m.factorial : ℝ)) ^ k ≤ (n.factorial : ℝ) * (((k : ℝ) + 1) * 2 ^ n) ^ k := by
    exact_mod_cast hnat
  have hnf : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  have hroot : (((n.factorial : ℝ) ^ ((1 : ℝ) / k)) ^ k) = n.factorial := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnf]
    field_simp
    simp
  have hrhs : (n.factorial : ℝ) * (((k : ℝ) + 1) * 2 ^ n) ^ k
      = (((k : ℝ) + 1) * 2 ^ n * ((n.factorial : ℝ) ^ ((1 : ℝ) / k))) ^ k := by
    conv_rhs => rw [mul_pow, hroot]
    ring
  rw [hrhs] at hreal
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by omega)).mp hreal

theorem pow_exp_le (k : ℕ) (hk : 1 ≤ k) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ n * Real.exp (-(t ^ k) / 2) ≤
      2 * (k + 1) * 4 ^ n * ((n.factorial : ℝ) ^ ((1 : ℝ) / k)) := by
  set m := ⌈(n : ℝ) / k⌉₊ with hm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hnm : n ≤ k * m := by
    have h := Nat.le_ceil ((n : ℝ) / k)
    rw [← hm, div_le_iff₀ hk0] at h
    exact_mod_cast (by linarith : (n : ℝ) ≤ k * m)
  have hmn : m ≤ n := by
    rw [hm]
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hk0]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  have hE := Real.exp_pos (-(t ^ k) / 2)
  have hE1 : Real.exp (-(t ^ k) / 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr; have : 0 < t ^ k := by positivity
    linarith
  have h1 := pow_mul_exp_le k m ht
  have h2 := pow_le_one_add_pow ht hnm
  have h3 := ceil_fact_le hk n
  rw [← hm] at h3
  have hm2 : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hmn
  have hfac1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hpow1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  calc t ^ n * Real.exp (-(t ^ k) / 2)
      ≤ (1 + t ^ (k * m)) * Real.exp (-(t ^ k) / 2) := mul_le_mul_of_nonneg_right h2 hE.le
    _ = Real.exp (-(t ^ k) / 2) + t ^ (k * m) * Real.exp (-(t ^ k) / 2) := by ring
    _ ≤ 1 + 2 ^ m * (m.factorial : ℝ) := add_le_add hE1 h1
    _ ≤ 2 * (2 ^ m * (m.factorial : ℝ)) := by nlinarith
    _ ≤ 2 * (2 ^ n * ((k + 1) * 2 ^ n * ((n.factorial : ℝ) ^ ((1 : ℝ) / k)))) := by
        gcongr
    _ = 2 * (k + 1) * 4 ^ n * ((n.factorial : ℝ) ^ ((1 : ℝ) / k)) := by
        have : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
        rw [this]; ring

end FlatE

section FlatF

open Filter Topology

theorem flat_decay {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    Tendsto (fun t : ℝ => t ^ j * Real.exp (-(t ^ k) / 2)) atTop (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ => t ^ k / 2) atTop atTop :=
    (tendsto_pow_atTop (by omega)).atTop_div_const (by norm_num)
  have h1 : Tendsto (fun t : ℝ => 2 ^ j * ((t ^ k / 2) ^ j * Real.exp (-(t ^ k / 2)))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp hs
    simpa using this.const_mul ((2 : ℝ) ^ j)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have e1 : t ^ j ≤ t ^ (k * j) := pow_le_pow_right₀ ht (by nlinarith)
    have e2 : t ^ (k * j) = 2 ^ j * (t ^ k / 2) ^ j := by
      rw [pow_mul, div_pow, ← mul_div_assoc]; field_simp
    have e3 : Real.exp (-(t ^ k) / 2) = Real.exp (-(t ^ k / 2)) := by congr 1; ring
    calc t ^ j * Real.exp (-(t ^ k) / 2)
        ≤ t ^ (k * j) * Real.exp (-(t ^ k) / 2) :=
          mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
      _ = 2 ^ j * ((t ^ k / 2) ^ j * Real.exp (-(t ^ k / 2))) := by rw [e2, e3]; ring

/-- the real flat function -/
noncomputable def flatFn (k : ℕ) (x : ℝ) : ℝ := if 0 < x then Real.exp (-((x ^ k)⁻¹)) else 0

/-- real parts of the complex iterated derivatives, zero on the negative axis -/
noncomputable def Fn (k n : ℕ) (y : ℝ) : ℝ :=
  if 0 < y then (iteratedDeriv n (gC k) (y : ℂ)).re else 0

theorem Fn_zero_of_le (k n : ℕ) {y : ℝ} (hy : y ≤ 0) : Fn k n y = 0 := by
  simp [Fn, not_lt.mpr hy]

theorem Fn_bound (k : ℕ) {ε : ℝ} (hε : ∀ u : ℂ, ‖u‖ ≤ ε → 1 / 2 ≤ (((1 + u) ^ k)⁻¹).re)
    (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    |Fn k n y| ≤ n.factorial * Real.exp (-((y ^ k)⁻¹) / 2) / (ε * y) ^ n := by
  simp only [Fn, hy, if_true]
  exact (Complex.abs_re_le_norm _).trans (gC_cauchy k hε hε0 hε1 n hy)

theorem Fn_hasDerivAt_pos (k n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Fn k n) (Fn k (n + 1) x) x := by
  have hU : (x : ℂ) ∈ rightHalf := by simp [rightHalf, hx]
  have hd := ((iteratedDeriv_gC_differentiableOn k n).differentiableAt
    (isOpen_rightHalf.mem_nhds hU)).hasDerivAt
  have h2 := hd.real_of_complex
  have heq : Fn k n =ᶠ[𝓝 x] fun y : ℝ => (iteratedDeriv n (gC k) (y : ℂ)).re := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [Fn, show 0 < y from hy]
  have := h2.congr_of_eventuallyEq heq
  simpa [Fn, hx, iteratedDeriv_succ] using this

theorem Fn_hasDerivAt_neg (k n : ℕ) {x : ℝ} (hx : x < 0) :
    HasDerivAt (Fn k n) (Fn k (n + 1) x) x := by
  have heq : Fn k n =ᶠ[𝓝 x] fun _ : ℝ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Fn_zero_of_le k n (le_of_lt hy)
  rw [Fn_zero_of_le k (n + 1) hx.le]
  exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq

theorem Fn_hasDerivAt_zero {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    HasDerivAt (Fn k n) (Fn k (n + 1) 0) 0 := by
  rw [Fn_zero_of_le k (n + 1) le_rfl]
  obtain ⟨ε, hε0, hε1, hε⟩ := exists_eps k
  have h0 : Fn k n 0 = 0 := Fn_zero_of_le k n le_rfl
  -- decay of the bound divided by `y`
  set c := (n.factorial : ℝ) * (ε ^ n)⁻¹ with hc
  have hlim : Tendsto (fun y : ℝ => c * ((y⁻¹) ^ (n + 1) * Real.exp (-((y⁻¹) ^ k) / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have := ((flat_decay hk (n + 1)).comp tendsto_inv_nhdsGT_zero).const_mul c
    simpa using this
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr (fun C hC => ?_)
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      c * ((y⁻¹) ^ (n + 1) * Real.exp (-((y⁻¹) ^ k) / 2)) < C :=
    hlim.eventually (gt_mem_nhds hC)
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with y hy
  simp only [zero_add, h0, sub_zero, smul_zero, Real.norm_eq_abs]
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [Fn_zero_of_le k n hy0, abs_zero]; exact mul_nonneg hC.le (abs_nonneg y)
  · have hb := Fn_bound k hε hε0 hε1 n hy0
    have hyy := hy hy0
    have halg : (n.factorial : ℝ) * Real.exp (-((y ^ k)⁻¹) / 2) / (ε * y) ^ n =
        (c * ((y⁻¹) ^ (n + 1) * Real.exp (-((y⁻¹) ^ k) / 2))) * y := by
      have hy' : y ≠ 0 := hy0.ne'
      have hε' : ε ≠ 0 := hε0.ne'
      rw [hc, mul_pow, inv_pow y k, inv_pow y (n + 1)]
      field_simp
      ring
    rw [halg] at hb
    rw [abs_of_pos hy0]
    calc |Fn k n y| ≤ _ := hb
      _ ≤ C * y := mul_le_mul_of_nonneg_right hyy.le hy0.le

theorem Fn_hasDerivAt {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (x : ℝ) :
    HasDerivAt (Fn k n) (Fn k (n + 1) x) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact Fn_hasDerivAt_neg k n h
  · subst h; exact Fn_hasDerivAt_zero hk n
  · exact Fn_hasDerivAt_pos k n h

theorem flatFn_eq_Fn (k : ℕ) : flatFn k = Fn k 0 := by
  funext y
  by_cases hy : 0 < y
  · have hg : gC k (y : ℂ) = ((Real.exp (-((y ^ k)⁻¹)) : ℝ) : ℂ) := by
      unfold gC; rw [Complex.ofReal_exp]; push_cast; rfl
    simp only [flatFn, Fn, hy, ite_true, iteratedDeriv_zero]
    rw [hg, Complex.ofReal_re]
  · simp [flatFn, Fn, hy]

end FlatF

section FlatG

open Filter Topology

theorem iteratedDeriv_flatFn {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    iteratedDeriv n (flatFn k) = Fn k n := by
  induction n with
  | zero => rw [iteratedDeriv_zero, flatFn_eq_Fn]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (Fn_hasDerivAt hk n x).deriv

theorem flatFn_contDiff {k : ℕ} (hk : 1 ≤ k) : ContDiff ℝ ∞ (flatFn k) :=
  contDiff_of_differentiable_iteratedDeriv (n := ⊤) (fun m _ => by
    rw [iteratedDeriv_flatFn hk m]
    exact fun x => (Fn_hasDerivAt hk m x).differentiableAt)

theorem flatFn_gevrey {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 1 + 1 / (k : ℝ) ≤ σ) :
    ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C (flatFn k) := by
  obtain ⟨ε, hε0, hε1, hε⟩ := exists_eps k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set C : ℝ := max (2 * ((k : ℝ) + 1)) (4 / ε) with hC
  have hC1 : 1 ≤ C := (by linarith : (1 : ℝ) ≤ 2 * ((k : ℝ) + 1)).trans (le_max_left _ _)
  refine ⟨C, hC1, fun n x => ?_⟩
  rw [iteratedDeriv_flatFn hk n]
  have hfac : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  rcases le_or_gt x 0 with hx | hx
  · rw [Fn_zero_of_le k n hx, abs_zero]; positivity
  · have hb := Fn_bound k hε hε0 hε1 n hx
    have ht : 0 < x⁻¹ := inv_pos.mpr hx
    have h2 := pow_exp_le k hk n ht
    have halg : (n.factorial : ℝ) * Real.exp (-((x ^ k)⁻¹) / 2) / (ε * x) ^ n =
        (n.factorial : ℝ) * (ε⁻¹) ^ n * ((x⁻¹) ^ n * Real.exp (-((x⁻¹) ^ k) / 2)) := by
      have hx' : x ≠ 0 := hx.ne'
      have hε' : ε ≠ 0 := hε0.ne'
      rw [inv_pow x k, inv_pow ε n, inv_pow x n, mul_pow]
      field_simp
    rw [halg] at hb
    have hnn : (0 : ℝ) ≤ (n.factorial : ℝ) * (ε⁻¹) ^ n := by positivity
    have h3 : (n.factorial : ℝ) * (ε⁻¹) ^ n * ((x⁻¹) ^ n * Real.exp (-((x⁻¹) ^ k) / 2))
        ≤ (n.factorial : ℝ) * (ε⁻¹) ^ n *
          (2 * ((k : ℝ) + 1) * 4 ^ n * ((n.factorial : ℝ) ^ ((1 : ℝ) / k))) :=
      mul_le_mul_of_nonneg_left h2 hnn
    have hrpow : (n.factorial : ℝ) * ((n.factorial : ℝ) ^ ((1 : ℝ) / k))
        = (n.factorial : ℝ) ^ (1 + (1 : ℝ) / k) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    have hmono : (n.factorial : ℝ) ^ (1 + (1 : ℝ) / k) ≤ (n.factorial : ℝ) ^ σ :=
      Real.rpow_le_rpow_of_exponent_le hfac hσ
    have hkey : (n.factorial : ℝ) * (ε⁻¹) ^ n *
          (2 * ((k : ℝ) + 1) * 4 ^ n * ((n.factorial : ℝ) ^ ((1 : ℝ) / k)))
        = (2 * ((k : ℝ) + 1)) * (4 / ε) ^ n *
          ((n.factorial : ℝ) * ((n.factorial : ℝ) ^ ((1 : ℝ) / k))) := by
      rw [div_pow, inv_pow]; ring
    have hCn : 2 * ((k : ℝ) + 1) * (4 / ε) ^ n ≤ C ^ (n + 1) := by
      rw [pow_succ, mul_comm (C ^ n) C]
      exact mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n) (by positivity) (by linarith)
    calc |Fn k n x| ≤ _ := hb
      _ ≤ _ := h3
      _ = (2 * ((k : ℝ) + 1)) * (4 / ε) ^ n * ((n.factorial : ℝ) ^ (1 + (1 : ℝ) / k)) := by
          rw [hkey, hrpow]
      _ ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ σ := by
          exact mul_le_mul hCn hmono (by positivity) (by positivity)

theorem flatFn_pos {k : ℕ} {x : ℝ} (hx : 0 < x) : 0 < flatFn k x := by
  simp [flatFn, hx, Real.exp_pos]

theorem flatFn_zero {k : ℕ} {x : ℝ} (hx : x ≤ 0) : flatFn k x = 0 := by
  simp [flatFn, not_lt.mpr hx]

end FlatG

/-! ## Stage C: bumps, steps, plateaus, mollifiers from a flat Gevrey function -/

/-- A flat Gevrey function: smooth, Gevrey of order `σ`, zero on `(-∞,0]`, positive on `(0,∞)`. -/
structure Flat (σ : ℝ) (f : ℝ → ℝ) : Prop where
  gev : IsGevrey σ f
  zero : ∀ x, x ≤ 0 → f x = 0
  pos : ∀ x, 0 < x → 0 < f x

section Step

variable {σ : ℝ} {f : ℝ → ℝ}

theorem Flat.nonneg (hf : Flat σ f) (x : ℝ) : 0 ≤ f x := by
  rcases le_or_gt x 0 with h | h
  · rw [hf.zero x h]
  · exact (hf.pos x h).le

/-- the bump supported in `[0,1]` -/
noncomputable def bump (f : ℝ → ℝ) (x : ℝ) : ℝ := f x * f (-1 * x + 1)

theorem Flat.bump_gevrey (hσ : 1 ≤ σ) (hf : Flat σ f) : IsGevrey σ (bump f) :=
  hf.gev.mul hσ (hf.gev.comp_affine (by linarith) (-1) 1)

theorem Flat.bump_nonneg (hf : Flat σ f) (x : ℝ) : 0 ≤ bump f x :=
  mul_nonneg (hf.nonneg _) (hf.nonneg _)

theorem Flat.bump_eq_zero_of_le (hf : Flat σ f) {x : ℝ} (hx : x ≤ 0) : bump f x = 0 := by
  simp [bump, hf.zero x hx]

theorem Flat.bump_eq_zero_of_ge (hf : Flat σ f) {x : ℝ} (hx : 1 ≤ x) : bump f x = 0 := by
  unfold bump; rw [hf.zero (-1 * x + 1) (by linarith)]; simp

theorem Flat.bump_pos (hf : Flat σ f) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < bump f x :=
  mul_pos (hf.pos _ h0) (hf.pos _ (by linarith))

theorem Flat.bump_continuous (hσ : 1 ≤ σ) (hf : Flat σ f) : Continuous (bump f) :=
  (hf.bump_gevrey hσ).1.continuous

noncomputable def bumpMass (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, bump f x

theorem Flat.bumpMass_pos (hσ : 1 ≤ σ) (hf : Flat σ f) : 0 < bumpMass f :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hf.bump_continuous hσ).intervalIntegrable 0 1) (fun x hx => hf.bump_pos hx.1 hx.2) one_pos

/-- the smooth step: `0` on `(-∞,0]`, `1` on `[1,∞)` -/
noncomputable def stepFn (f : ℝ → ℝ) (t : ℝ) : ℝ := (∫ x in (0 : ℝ)..t, bump f x) / bumpMass f

theorem Flat.hasDerivAt_step (hσ : 1 ≤ σ) (hf : Flat σ f) (t : ℝ) :
    HasDerivAt (stepFn f) (bump f t / bumpMass f) t := by
  have hc := hf.bump_continuous hσ
  have := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hc.continuousAt
  exact this.div_const _

theorem Flat.deriv_step (hσ : 1 ≤ σ) (hf : Flat σ f) :
    deriv (stepFn f) = fun t => (bumpMass f)⁻¹ * bump f t := by
  funext t
  rw [(hf.hasDerivAt_step hσ t).deriv, div_eq_inv_mul]

theorem Flat.step_contDiff (hσ : 1 ≤ σ) (hf : Flat σ f) : ContDiff ℝ ∞ (stepFn f) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hf.hasDerivAt_step hσ t).differentiableAt, ?_⟩
  rw [hf.deriv_step hσ]
  exact contDiff_const.mul (hf.bump_gevrey hσ).1

theorem Flat.step_eq_zero (hσ : 1 ≤ σ) (hf : Flat σ f) {t : ℝ} (ht : t ≤ 0) : stepFn f t = 0 := by
  unfold stepFn
  have : ∫ x in (0 : ℝ)..t, bump f x = 0 := by
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    have : ∫ x in t..(0:ℝ), bump f x = ∫ x in t..(0:ℝ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le ht] at hx
      exact hf.bump_eq_zero_of_le hx.2
    simp [this]
  rw [this, zero_div]

theorem Flat.step_eq_one (hσ : 1 ≤ σ) (hf : Flat σ f) {t : ℝ} (ht : 1 ≤ t) : stepFn f t = 1 := by
  unfold stepFn
  have hc := hf.bump_continuous hσ
  have h2 : ∫ x in (1 : ℝ)..t, bump f x = 0 := by
    have : ∫ x in (1 : ℝ)..t, bump f x = ∫ x in (1 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le ht] at hx
      exact hf.bump_eq_zero_of_ge hx.1
    simp [this]
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 1 t)
  rw [← h3, h2, add_zero]
  exact div_self (hf.bumpMass_pos hσ).ne'

theorem Flat.step_mono (hσ : 1 ≤ σ) (hf : Flat σ f) : Monotone (stepFn f) := by
  refine monotone_of_deriv_nonneg (fun t => (hf.hasDerivAt_step hσ t).differentiableAt) (fun t => ?_)
  rw [(hf.hasDerivAt_step hσ t).deriv]
  exact div_nonneg (hf.bump_nonneg t) (hf.bumpMass_pos hσ).le

theorem Flat.step_nonneg (hσ : 1 ≤ σ) (hf : Flat σ f) (t : ℝ) : 0 ≤ stepFn f t := by
  rcases le_or_gt t 0 with h | h
  · rw [hf.step_eq_zero hσ h]
  · unfold stepFn
    exact div_nonneg (intervalIntegral.integral_nonneg h.le (fun x _ => hf.bump_nonneg x))
      (hf.bumpMass_pos hσ).le

theorem Flat.step_le_one (hσ : 1 ≤ σ) (hf : Flat σ f) (t : ℝ) : stepFn f t ≤ 1 := by
  rcases le_or_gt t 1 with h | h
  · calc stepFn f t ≤ stepFn f 1 := hf.step_mono hσ h
      _ = 1 := hf.step_eq_one hσ le_rfl
  · rw [hf.step_eq_one hσ h.le]

theorem Flat.step_gevrey (hσ : 1 ≤ σ) (hf : Flat σ f) : IsGevrey σ (stepFn f) := by
  refine IsGevrey.of_deriv (by linarith) (hf.step_contDiff hσ) (hf.deriv_step hσ) 1 (fun x => ?_) ?_
  · rw [abs_of_nonneg (hf.step_nonneg hσ x)]; exact hf.step_le_one hσ x
  · exact (IsGevrey.const (by linarith) (bumpMass f)⁻¹).mul hσ (hf.bump_gevrey hσ)

/-- plateau: `1` on `[c-r, c+r]`, `0` outside `(c-2r, c+2r)`, values in `[0,1]`. -/
noncomputable def plateau (f : ℝ → ℝ) (c r : ℝ) (x : ℝ) : ℝ :=
  stepFn f ((1 / r) * x + (-(c - 2 * r) / r)) * stepFn f ((-1 / r) * x + ((c + 2 * r) / r))

theorem Flat.plateau_gevrey (hσ : 1 ≤ σ) (hf : Flat σ f) (c r : ℝ) :
    IsGevrey σ (plateau f c r) :=
  (hf.step_gevrey hσ).comp_affine (by linarith) _ _ |>.mul hσ
    ((hf.step_gevrey hσ).comp_affine (by linarith) _ _)

theorem Flat.plateau_nonneg (hσ : 1 ≤ σ) (hf : Flat σ f) (c r x : ℝ) : 0 ≤ plateau f c r x :=
  mul_nonneg (hf.step_nonneg hσ _) (hf.step_nonneg hσ _)

theorem Flat.plateau_le_one (hσ : 1 ≤ σ) (hf : Flat σ f) (c r x : ℝ) : plateau f c r x ≤ 1 := by
  unfold plateau
  have a := hf.step_le_one hσ ((1 / r) * x + (-(c - 2 * r) / r))
  have b := hf.step_le_one hσ ((-1 / r) * x + ((c + 2 * r) / r))
  have a0 := hf.step_nonneg hσ ((1 / r) * x + (-(c - 2 * r) / r))
  have b0 := hf.step_nonneg hσ ((-1 / r) * x + ((c + 2 * r) / r))
  nlinarith

theorem arg1_eq {c r : ℝ} (x : ℝ) (hr : 0 < r) :
    (1 / r) * x + (-(c - 2 * r) / r) = (x - c + 2 * r) / r := by field_simp; ring

theorem arg2_eq {c r : ℝ} (x : ℝ) (hr : 0 < r) :
    (-1 / r) * x + ((c + 2 * r) / r) = (c + 2 * r - x) / r := by field_simp; ring

theorem Flat.plateau_eq_one (hσ : 1 ≤ σ) (hf : Flat σ f) {c r x : ℝ} (hr : 0 < r)
    (hx : x ∈ Set.Icc (c - r) (c + r)) : plateau f c r x = 1 := by
  unfold plateau
  rw [hf.step_eq_one hσ, hf.step_eq_one hσ, mul_one]
  · rw [arg2_eq x hr, le_div_iff₀ hr]; linarith [hx.2]
  · rw [arg1_eq x hr, le_div_iff₀ hr]; linarith [hx.1]

theorem Flat.plateau_eq_zero (hσ : 1 ≤ σ) (hf : Flat σ f) {c r x : ℝ} (hr : 0 < r)
    (hx : x ∉ Set.Ioo (c - 2 * r) (c + 2 * r)) : plateau f c r x = 0 := by
  unfold plateau
  have hcase : x ≤ c - 2 * r ∨ c + 2 * r ≤ x := by
    by_contra hcon
    push_neg at hcon
    exact hx ⟨hcon.1, hcon.2⟩
  rcases hcase with h | h
  · rw [hf.step_eq_zero hσ, zero_mul]
    rw [arg1_eq x hr, div_nonpos_iff]; right; constructor <;> linarith
  · rw [hf.step_eq_zero hσ (t := (-1 / r) * x + ((c + 2 * r) / r)), mul_zero]
    rw [arg2_eq x hr, div_nonpos_iff]; right; constructor <;> linarith

end Step

section Final

open Filter Topology

variable {σ : ℝ} {f : ℝ → ℝ}

/-- bump supported in `[a,b]` -/
noncomputable def bumpOn (f : ℝ → ℝ) (a b : ℝ) (x : ℝ) : ℝ :=
  bump f ((1 / (b - a)) * x + (-a / (b - a)))

theorem bumpOn_arg {a b : ℝ} (hab : a < b) (x : ℝ) :
    (1 / (b - a)) * x + (-a / (b - a)) = (x - a) / (b - a) := by
  have : b - a ≠ 0 := by linarith
  field_simp; ring

theorem Flat.bumpOn_gevrey (hσ : 1 ≤ σ) (hf : Flat σ f) (a b : ℝ) : IsGevrey σ (bumpOn f a b) :=
  (hf.bump_gevrey hσ).comp_affine (by linarith) _ _

theorem Flat.bumpOn_eq_zero (hf : Flat σ f) {a b x : ℝ} (hab : a < b) (hx : x ∉ Set.Ioo a b) :
    bumpOn f a b x = 0 := by
  unfold bumpOn
  rw [bumpOn_arg hab]
  have hba : 0 < b - a := by linarith
  have hcase : x ≤ a ∨ b ≤ x := by
    by_contra hcon
    push_neg at hcon
    exact hx ⟨hcon.1, hcon.2⟩
  rcases hcase with h | h
  · exact hf.bump_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
  · exact hf.bump_eq_zero_of_ge ((one_le_div hba).mpr (by linarith))

theorem Flat.bumpOn_pos_mid (hf : Flat σ f) {a b : ℝ} (hab : a < b) :
    0 < bumpOn f a b ((a + b) / 2) := by
  unfold bumpOn
  rw [bumpOn_arg hab]
  have hba : 0 < b - a := by linarith
  have : ((a + b) / 2 - a) / (b - a) = 1 / 2 := by field_simp; ring
  rw [this]
  exact hf.bump_pos (by norm_num) (by norm_num)

theorem hasCompactSupport_of_zero_off {g : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ x, x ∉ K → g x = 0) : HasCompactSupport g :=
  HasCompactSupport.intro hK h

theorem tsupport_subset_of_zero_off {g : ℝ → ℝ} {K : Set ℝ} (hK : IsClosed K)
    (h : ∀ x, x ∉ K → g x = 0) : tsupport g ⊆ K := by
  refine closure_minimal (fun x hx => ?_) hK
  by_contra hxK
  exact hx (h x hxK)

theorem Flat.exists_mollifier (hσ : 1 ≤ σ) (hf : Flat σ f) {a b : ℝ} (hab : a < b) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Set.Ioo a b ∧
      (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1 ∧ ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C ρ := by
  set a' := a + (b - a) / 4 with ha'
  set b' := b - (b - a) / 4 with hb'
  have hab' : a' < b' := by rw [ha', hb']; linarith
  set g := bumpOn f a' b' with hg
  have hgG : IsGevrey σ g := hf.bumpOn_gevrey hσ a' b'
  have hgnn : ∀ x, 0 ≤ g x := fun x => hf.bump_nonneg _
  have hzero : ∀ x, x ∉ Set.Icc a' b' → g x = 0 := fun x hx =>
    hf.bumpOn_eq_zero hab' (fun hx' => hx ⟨hx'.1.le, hx'.2.le⟩)
  have hcs : HasCompactSupport g := hasCompactSupport_of_zero_off isCompact_Icc hzero
  have hI : 0 < ∫ x, g x :=
    hgG.1.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs hgnn
      (x := (a' + b') / 2) (hf.bumpOn_pos_mid hab').ne'
  set I := ∫ x, g x with hIdef
  have hρG : IsGevrey σ (fun x => I⁻¹ * g x) :=
    (IsGevrey.const (by linarith) I⁻¹).mul hσ hgG
  obtain ⟨hρ1, C, hC, hCb⟩ := hρG
  refine ⟨fun x => I⁻¹ * g x, hρ1, ?_, ?_, fun x => mul_nonneg (inv_nonneg.mpr hI.le) (hgnn x),
    ?_, C, hC, hCb⟩
  · exact hasCompactSupport_of_zero_off (K := Set.Icc a' b') isCompact_Icc (fun x hx => by simp [hzero x hx])
  · refine (tsupport_subset_of_zero_off (K := Set.Icc a' b') isClosed_Icc (g := fun x => I⁻¹ * g x)
      (fun x hx => by simp [hzero x hx])).trans ?_
    intro x hx
    constructor
    · have := hx.1; rw [ha'] at this; linarith
    · have := hx.2; rw [hb'] at this; linarith
  · rw [MeasureTheory.integral_const_mul, ← hIdef, inv_mul_cancel₀ hI.ne']

theorem Flat.exists_cutoff (hσ : 1 ≤ σ) (hf : Flat σ f) {K U : Set ℝ} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ K, χ x = 1) ∧ ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C χ := by
  let P : Set ℝ → Prop := fun S => ∃ χ : ℝ → ℝ, IsGevrey σ χ ∧
    (∃ K' : Set ℝ, IsCompact K' ∧ K' ⊆ U ∧ ∀ x, x ∉ K' → χ x = 0) ∧
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ S, χ x = 1)
  have hσ0 : 0 ≤ σ := by linarith
  have hP : P K := by
    refine hK.induction_on ?_ ?_ ?_ ?_
    · refine ⟨fun _ => 0, IsGevrey.const hσ0 0, ⟨∅, isCompact_empty, Set.empty_subset _, fun _ _ => rfl⟩,
        fun _ => ⟨le_rfl, zero_le_one⟩, fun x hx => absurd hx (Set.notMem_empty x)⟩
    · intro S T hST ⟨χ, h1, h2, h3, h4⟩
      exact ⟨χ, h1, h2, h3, fun x hx => h4 x (hST hx)⟩
    · intro S T ⟨χ₁, g1, ⟨K₁, hK₁, hK₁U, hz₁⟩, r1, e1⟩ ⟨χ₂, g2, ⟨K₂, hK₂, hK₂U, hz₂⟩, r2, e2⟩
      refine ⟨fun x => 1 - (1 - χ₁ x) * (1 - χ₂ x), ?_, ⟨K₁ ∪ K₂, hK₁.union hK₂,
        Set.union_subset hK₁U hK₂U, ?_⟩, fun x => ?_, ?_⟩
      · exact (IsGevrey.const hσ0 1).sub hσ0
          (((IsGevrey.const hσ0 1).sub hσ0 g1).mul hσ ((IsGevrey.const hσ0 1).sub hσ0 g2))
      · intro x hx
        have a1 := hz₁ x (fun h => hx (Or.inl h))
        have a2 := hz₂ x (fun h => hx (Or.inr h))
        simp [a1, a2]
      · have a1 := r1 x
        have a2 := r2 x
        constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, mul_nonneg (sub_nonneg.mpr a1.2) (sub_nonneg.mpr a2.2),
          mul_le_mul_of_nonneg_right (by linarith [a1.1] : 1 - χ₁ x ≤ 1) (by linarith [a2.2] : 0 ≤ 1 - χ₂ x)]
      · intro x hx
        rcases hx with hx | hx
        · simp [e1 x hx]
        · simp [e2 x hx]
    · intro x hxK
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x (hKU hxK)
      set r := ε / 4 with hr
      have hr0 : 0 < r := by rw [hr]; linarith
      refine ⟨Set.Icc (x - r) (x + r), mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
      refine ⟨plateau f x r, hf.plateau_gevrey hσ x r,
        ⟨Set.Icc (x - 2 * r) (x + 2 * r), isCompact_Icc, ?_, ?_⟩,
        fun y => ⟨hf.plateau_nonneg hσ x r y, hf.plateau_le_one hσ x r y⟩,
        fun y hy => hf.plateau_eq_one hσ hr0 hy⟩
      · intro y hy
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      · intro y hy
        exact hf.plateau_eq_zero hσ hr0 (fun h => hy ⟨h.1.le, h.2.le⟩)
  obtain ⟨χ, hG, ⟨K', hK', hK'U, hz⟩, hr, he⟩ := hP
  exact ⟨χ, hG.1, hasCompactSupport_of_zero_off hK' hz,
    (tsupport_subset_of_zero_off hK'.isClosed hz).trans hK'U, hr, he, hG.2⟩

end Final

/-- Stage A conclusion: for every order `σ > 1` there is a flat Gevrey function.  We take an
integer `k ≥ 1/(σ-1)` and `exp(-(x^k)⁻¹)`, which is Gevrey of order `1 + 1/k ≤ σ`; the bound at
order `σ` follows (a weaker statement than the order-`1+1/k` bound, since `(n!)^s` is monotone in `s`). -/
theorem exists_flat (σ : ℝ) (hσ : 1 < σ) : ∃ f : ℝ → ℝ, Flat σ f := by
  have hs : 0 < σ - 1 := by linarith
  set k : ℕ := ⌈1 / (σ - 1)⌉₊ with hkdef
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    have := Nat.ceil_pos.mpr (show 0 < 1 / (σ - 1) by positivity)
    omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk' : 1 / (σ - 1) ≤ k := Nat.le_ceil _
  have h1 : 1 ≤ (k : ℝ) * (σ - 1) := by
    rwa [div_le_iff₀ hs] at hk'
  have hσ' : 1 + 1 / (k : ℝ) ≤ σ := by
    have : 1 / (k : ℝ) ≤ σ - 1 := by rw [div_le_iff₀ hk0]; linarith
    linarith
  obtain ⟨C, hC1, hCb⟩ := flatFn_gevrey hk1 hσ'
  exact ⟨flatFn k, ⟨flatFn_contDiff hk1, C, hC1, hCb⟩, fun x hx => flatFn_zero hx,
    fun x hx => flatFn_pos hx⟩

theorem compact_gevrey_cutoffs :
    (∀ p : ℝ, 2 < p → ∃ σ : ℝ, 1 < σ ∧ σ < p / 2) ∧
    ∀ σ : ℝ, 1 < σ →
      (∀ I J : Set ℝ, Bornology.IsBounded I → closure I ⊆ interior J →
        ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ interior J ∧
          (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ I, χ x = 1) ∧
          ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C χ) ∧
      (∀ a b : ℝ, a < b →
        ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Set.Ioo a b ∧
          (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1 ∧ ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C ρ) := by
  refine ⟨fun p hp => ⟨(1 + p / 2) / 2, by linarith, by linarith⟩, fun σ hσ => ?_⟩
  obtain ⟨f, hf⟩ := exists_flat σ hσ
  refine ⟨fun I J hI hIJ => ?_, fun a b hab => hf.exists_mollifier hσ.le hab⟩
  obtain ⟨χ, h1, h2, h3, h4, h5, h6⟩ :=
    hf.exists_cutoff hσ.le hI.isCompact_closure isOpen_interior hIJ
  exact ⟨χ, h1, h2, h3, h4, fun x hx => h5 x (subset_closure hx), h6⟩

end NlsGge.InfiniteVolume.Analysis
