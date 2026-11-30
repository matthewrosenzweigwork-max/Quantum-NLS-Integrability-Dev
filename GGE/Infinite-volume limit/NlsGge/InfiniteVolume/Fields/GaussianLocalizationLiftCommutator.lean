import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftParseval
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftCommutatorAlg
import NlsGge.InfiniteVolume.Fields.PrecisionFourier

/-!
# ST-07 bridge (b) (signed worker): `χ₀ m = Q⁻¹[Q,χ₀](χ₁ m)` in tested Fourier form.

Real Gevrey tests `χ₀ cos(ξ ·)`, `χ₀ sin(ξ ·)`, the Parseval pairing on a cell and the
Fourier symbol of `Q` combine with `commutator_row_hasSum`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace NlsGge.Probability.Lift

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.InfiniteVolume.PositiveEnergy
  NlsGge.Signed

theorem iteratedDeriv_cos_affine (ξ : ℝ) (n : ℕ) :
    ∀ θ : ℝ, iteratedDeriv n (fun x => Real.cos (ξ * x + θ)) =
      fun x => ξ ^ n * Real.cos (ξ * x + θ + n * (Real.pi / 2)) := by
  induction n with
  | zero => intro θ; simp
  | succ n ih =>
    intro θ
    rw [iteratedDeriv_succ']
    have hd : deriv (fun x => Real.cos (ξ * x + θ)) =
        fun x => ξ * Real.cos (ξ * x + (θ + Real.pi / 2)) := by
      funext x
      have h : HasDerivAt (fun x => Real.cos (ξ * x + θ)) (-Real.sin (ξ * x + θ) * ξ) x := by
        have := ((hasDerivAt_id x).const_mul ξ |>.add_const θ).cos
        simpa using this
      rw [h.deriv, show ξ * x + (θ + Real.pi / 2) = (ξ * x + θ) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two]
      ring
    rw [hd]
    have := ih (θ + Real.pi / 2)
    funext x
    have h3 := iteratedDeriv_fun_const_smul_field (n := n) (x := x) ξ
      (fun y => Real.cos (ξ * y + (θ + Real.pi / 2)))
    simp only [smul_eq_mul] at h3
    rw [h3, congrFun this x]
    push_cast
    ring_nf

theorem gevreyBound_cos_affine {σ : ℝ} (hσ : 0 ≤ σ) (ξ θ : ℝ) :
    GevreyBound σ (max 1 |ξ|) (fun x => Real.cos (ξ * x + θ)) := by
  intro n x
  rw [iteratedDeriv_cos_affine, abs_mul, abs_pow]
  have h1 : |Real.cos (ξ * x + θ + n * (Real.pi / 2))| ≤ 1 := Real.abs_cos_le_one _
  have hC : 1 ≤ max 1 |ξ| := le_max_left _ _
  have h2 : |ξ| ^ n ≤ (max 1 |ξ|) ^ (n + 1) :=
    (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) n).trans
      (pow_le_pow_right₀ hC (Nat.le_succ n))
  have h3 := one_le_fact_rpow n hσ
  calc |ξ| ^ n * |Real.cos (ξ * x + θ + n * (Real.pi / 2))| ≤ |ξ| ^ n * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |ξ| ^ n := mul_one _
    _ ≤ (max 1 |ξ|) ^ (n + 1) * 1 := by rw [mul_one]; exact h2
    _ ≤ (max 1 |ξ|) ^ (n + 1) * ((n.factorial : ℝ) ^ σ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

theorem isGevrey_cos_affine {σ : ℝ} (hσ : 0 ≤ σ) (ξ θ : ℝ) :
    IsGevrey σ (fun x => Real.cos (ξ * x + θ)) :=
  ⟨Real.contDiff_cos.comp (by fun_prop), max 1 |ξ|, le_max_left _ _, gevreyBound_cos_affine hσ ξ θ⟩

theorem isGevrey_cos {σ : ℝ} (hσ : 0 ≤ σ) (ξ : ℝ) : IsGevrey σ (fun x => Real.cos (ξ * x)) := by
  simpa using isGevrey_cos_affine hσ ξ 0

theorem isGevrey_sin {σ : ℝ} (hσ : 0 ≤ σ) (ξ : ℝ) : IsGevrey σ (fun x => Real.sin (ξ * x)) := by
  have := isGevrey_cos_affine hσ ξ (-(Real.pi / 2))
  have h : (fun x => Real.cos (ξ * x + -(Real.pi / 2))) = fun x => Real.sin (ξ * x) := by
    funext x; rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two]
  rwa [h] at this

theorem conj_multiplierFT (φ : ℝ → ℝ) (r : ℝ) :
    starRingEnd ℂ (multiplierFT φ r) = multiplierFT φ (-r) := by
  unfold multiplierFT
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
  congr 2
  push_cast
  ring

theorem multiplierFT_cos_sin_decomp {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (α β : ℝ) :
    multiplierFT χ (α - β) =
      multiplierFT (fun x => χ x * Real.cos (α * x)) (-β) -
        Complex.I * multiplierFT (fun x => χ x * Real.sin (α * x)) (-β) := by
  have hint : ∀ (u : ℝ → ℝ), Continuous u → HasCompactSupport (fun x => χ x * u x) →
      Integrable (fun x : ℝ => ((χ x * u x : ℝ) : ℂ) *
        Complex.exp (-((-β * x : ℝ) : ℂ) * Complex.I)) := by
    intro u hu hcu
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.mul_right ?_
    exact hcu.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hcχ : HasCompactSupport (fun x => χ x * Real.cos (α * x)) := hc.mul_right
  have hsχ : HasCompactSupport (fun x => χ x * Real.sin (α * x)) := hc.mul_right
  have h1 := hint _ (by fun_prop) hcχ
  have h2 := hint _ (by fun_prop) hsχ
  unfold multiplierFT
  rw [← integral_const_mul, ← integral_sub h1 (h2.const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have e : Complex.exp (-(((α - β) * x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((α * x : ℝ) : ℂ) * Complex.I) * Complex.exp (-((-β * x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (-((α * x : ℝ) : ℂ) * Complex.I) =
      (Real.cos (α * x) : ℂ) - Complex.I * (Real.sin (α * x) : ℂ) := by
    have h : -((α * x : ℝ) : ℂ) * Complex.I = ((-(α * x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  beta_reduce
  rw [e, e2]
  push_cast
  ring

section Rows

open NlsGge.Thermodynamic.GaussianLocalization

theorem vanish_outside_of_tsupport {f : ℝ → ℂ} {a T : ℝ} (hT : 0 < T)
    (hs : tsupport f ⊆ Ioo a (a + T)) : ∀ x, x ∉ Ioc a (a + T) → f x = 0 := by
  intro x hx
  by_contra h
  exact hx (Ioo_subset_Ioc_self (hs (subset_tsupport _ (Function.mem_support.mpr h))))

/-- Parseval pairing of a cell function `ψ` against a real test `q`. -/
theorem hasSum_cell_mul_realTest {T : ℝ} (hT : 0 < T) (a : ℝ) {ψ : ℝ → ℂ} (hψc : Continuous ψ)
    (hψ : ∀ x, x ∉ Ioc a (a + T) → ψ x = 0) {q : ℝ → ℝ} (hqc : Continuous q)
    (hq : ∀ x, x ∉ Ioc a (a + T) → q x = 0) :
    HasSum (fun n : ℤ => cellFourierCoeff T ψ n *
        (((Real.sqrt T : ℝ) : ℂ)⁻¹ * multiplierFT q (-(freq T n))))
      (∫ x : ℝ, ψ x * (q x : ℂ)) := by
  have H := hasSum_cellFourierCoeff_mul_conj hT a (g := fun x => (q x : ℂ)) hψc
    (Complex.continuous_ofReal.comp hqc) hψ (fun x hx => by simp [hq x hx])
  have e : ∀ n : ℤ, starRingEnd ℂ (cellFourierCoeff T (fun x => (q x : ℂ)) n) =
      ((Real.sqrt T : ℝ) : ℂ)⁻¹ * multiplierFT q (-(freq T n)) := by
    intro n
    rw [NlsGge.Thermodynamic.GaussianLocalization.cellFourierCoeff_ofReal, map_mul, map_inv₀,
      Complex.conj_ofReal, conj_multiplierFT]
  simpa only [e, Complex.conj_ofReal] using H

/-- Parseval pairing of a cell function `ψ` against the modulated test `χ e^{iξ_k x}`. -/
theorem hasSum_cell_mul_expTest {T : ℝ} (hT : 0 < T) (a : ℝ) {ψ : ℝ → ℂ} (hψc : Continuous ψ)
    (hψ : ∀ x, x ∉ Ioc a (a + T) → ψ x = 0) {χ : ℝ → ℝ} (hχc : Continuous χ)
    (hχ : ∀ x, x ∉ Ioc a (a + T) → χ x = 0) (k : ℤ) :
    HasSum (fun n : ℤ => cellFourierCoeff T ψ n *
        (((Real.sqrt T : ℝ) : ℂ)⁻¹ * multiplierFT χ (freq T k - freq T n)))
      (∫ x : ℝ, ψ x * ((χ x : ℂ) * Complex.exp (-((freq T k * x : ℝ) : ℂ) * Complex.I))) := by
  let G : ℝ → ℂ := fun x => (χ x : ℂ) * Complex.exp (((freq T k * x : ℝ) : ℂ) * Complex.I)
  have hGc : Continuous G := by fun_prop
  have hG : ∀ x, x ∉ Ioc a (a + T) → G x = 0 := fun x hx => by simp [G, hχ x hx]
  have H := hasSum_cellFourierCoeff_mul_conj hT a hψc hGc hψ hG
  have e : ∀ n : ℤ, starRingEnd ℂ (cellFourierCoeff T G n) =
      ((Real.sqrt T : ℝ) : ℂ)⁻¹ * multiplierFT χ (freq T k - freq T n) := by
    intro n
    unfold cellFourierCoeff multiplierFT
    rw [map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
    congr 2
    funext x
    simp only [G, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have e2 : (fun x : ℝ => ψ x * starRingEnd ℂ (G x)) =
      fun x => ψ x * ((χ x : ℂ) * Complex.exp (-((freq T k * x : ℝ) : ℂ) * Complex.I)) := by
    funext x
    simp only [G, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
    congr 3
    ring
  simp only [e, e2] at H
  exact H

/-- The tested locality identity: `Σ_n S_n a_{kn} c₁_n = 0`, from locality of `m` against the real
Gevrey tests `χ₀ cos(ξ_k ·)`, `χ₀ sin(ξ_k ·)` and `χ₁ = 1` on `tsupport χ₀`. -/
theorem hasSum_tested_row {p b σ : ℝ} {sc : ℕ → ℝ} (hp : 0 < p) (hσ1 : 1 ≤ σ) (hgap : 2 * σ < p)
    (hb : 0 < b) (hsc : IsConvexReference p b sc)
    {χ0 χ1 : ℝ → ℝ} (h0 : IsGevrey σ χ0) (hc0 : HasCompactSupport χ0) (h1 : IsGevrey σ χ1)
    {T a : ℝ} (hT : 0 < T) (hsupp0 : tsupport χ0 ⊆ Ioo a (a + T))
    (hsupp1 : tsupport χ1 ⊆ Ioo a (a + T))
    (hone : ∀ x ∈ tsupport χ0, χ1 x = 1) {m : ℝ → ℂ} (hm : Continuous m) {I : Set ℝ}
    (hI : tsupport χ0 ⊆ I)
    (hloc : ∀ h : ℝ → ℝ, IsGevrey σ h → HasCompactSupport h → tsupport h ⊆ I →
      ∫ x : ℝ, m x * ((∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) h x : ℝ) : ℂ) = 0)
    (k : ℤ) :
    HasSum (fun n : ℤ => ((evenSeries sc (freq T n) : ℝ) : ℂ) * (((T⁻¹ : ℝ) : ℂ) *
      multiplierFT χ0 (freq T k - freq T n)) *
        cellFourierCoeff T (fun x => (χ1 x : ℂ) * m x) n) 0 := by
  have hσ0 : 0 ≤ σ := by linarith
  set ψ : ℝ → ℂ := fun x => (χ1 x : ℂ) * m x with hψdef
  have hχ1c : Continuous χ1 := h1.1.continuous
  have hψc : Continuous ψ := (Complex.continuous_ofReal.comp hχ1c).mul hm
  have hχ1van : ∀ x, x ∉ Ioc a (a + T) → χ1 x = 0 := by
    intro x hx
    by_contra h
    exact hx (Ioo_subset_Ioc_self (hsupp1 (subset_tsupport _ (Function.mem_support.mpr h))))
  have hψ : ∀ x, x ∉ Ioc a (a + T) → ψ x = 0 := fun x hx => by simp [ψ, hχ1van x hx]
  -- one real test
  have key : ∀ u : ℝ → ℝ, IsGevrey σ u → Continuous u →
      HasCompactSupport (fun x => χ0 x * u x) →
      HasSum (fun n : ℤ => cellFourierCoeff T ψ n * (((Real.sqrt T : ℝ) : ℂ)⁻¹ *
        (((evenSeries sc (freq T n) : ℝ) : ℂ) *
          multiplierFT (fun x => χ0 x * u x) (-(freq T n))))) 0 := by
    intro u hu huc hcu
    have hg : IsGevrey σ (fun x => χ0 x * u x) := h0.mul hσ1 hu
    have hsub : tsupport (fun x => χ0 x * u x) ⊆ tsupport χ0 := tsupport_mul_subset_left
    obtain ⟨⟨hQg, hQc⟩, hQs, -, -⟩ := convex_precision_series_local hσ0 hgap hb hsc hg hcu
    set q : ℝ → ℝ := fun x => ∑' j : ℕ, sc j * (-1 : ℝ) ^ j *
      iteratedDeriv (2 * j) (fun x => χ0 x * u x) x with hq
    have hqs : tsupport q ⊆ Ioo a (a + T) := hQs.trans (hsub.trans hsupp0)
    have hqvan : ∀ x, x ∉ Ioc a (a + T) → q x = 0 := by
      intro x hx
      by_contra h
      exact hx (Ioo_subset_Ioc_self (hqs (subset_tsupport _ (Function.mem_support.mpr h))))
    have H := hasSum_cell_mul_realTest hT a hψc hψ hQg.1.continuous hqvan
    have hint : ∫ x : ℝ, ψ x * (q x : ℂ) = 0 := by
      have h2 : (fun x : ℝ => ψ x * (q x : ℂ)) = fun x => m x * (q x : ℂ) := by
        funext x
        by_cases hx : q x = 0
        · simp [hx]
        · have hxs : x ∈ tsupport χ0 := hsub (hQs (subset_tsupport _ (Function.mem_support.mpr hx)))
          simp only [ψ, hone x hxs]
          simp
      rw [h2]
      exact hloc _ hg hcu (hsub.trans hI)
    rw [hint] at H
    have hFT : ∀ n : ℤ, multiplierFT q (-(freq T n)) = ((evenSeries sc (freq T n) : ℝ) : ℂ) *
        multiplierFT (fun x => χ0 x * u x) (-(freq T n)) := by
      intro n
      have := multiplierFT_precision_series hp hσ0 hgap hb hsc hg hcu (-(freq T n))
      rw [evenSeries_even] at this
      exact this
    simpa only [hFT] using H
  have hcos := key (fun x => Real.cos (freq T k * x)) (isGevrey_cos hσ0 _) (by fun_prop)
    hc0.mul_right
  have hsin := key (fun x => Real.sin (freq T k * x)) (isGevrey_sin hσ0 _) (by fun_prop)
    hc0.mul_right
  have hsq : ((Real.sqrt T : ℝ) : ℂ)⁻¹ * ((Real.sqrt T : ℝ) : ℂ)⁻¹ = ((T⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← sq]
    have : ((Real.sqrt T : ℝ) : ℂ) ^ 2 = (T : ℂ) := by exact_mod_cast Real.sq_sqrt hT.le
    rw [this]; push_cast; rfl
  have hall := (hcos.mul_left (((Real.sqrt T : ℝ) : ℂ)⁻¹)).sub
    (hsin.mul_left (Complex.I * ((Real.sqrt T : ℝ) : ℂ)⁻¹))
  simp only [mul_zero, sub_zero] at hall
  convert hall using 1
  funext n
  rw [multiplierFT_cos_sin_decomp h0.1.continuous hc0]
  rw [← hsq]
  ring

/-- The multiplication row: `(χ₀ ψ)^_k = Σ_n T⁻¹ χ̂₀(ξ_k - ξ_n) ψ̂_n` for cell functions. -/
theorem hasSum_mult_row {T a : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ} (hψc : Continuous ψ)
    (hψ : ∀ x, x ∉ Ioc a (a + T) → ψ x = 0) {χ0 χ1 : ℝ → ℝ} (hχc : Continuous χ0)
    (hχ : ∀ x, x ∉ Ioc a (a + T) → χ0 x = 0) (hψχ : ∀ x, χ0 x ≠ 0 → χ1 x = 1)
    {m : ℝ → ℂ} (hψm : ψ = fun x => (χ1 x : ℂ) * m x) (k : ℤ) :
    HasSum (fun n : ℤ => (((T⁻¹ : ℝ) : ℂ) * multiplierFT χ0 (freq T k - freq T n)) *
      cellFourierCoeff T ψ n) (cellFourierCoeff T (fun x => (χ0 x : ℂ) * m x) k) := by
  have H := hasSum_cell_mul_expTest hT a hψc hψ hχc hχ k
  have hsq : ((Real.sqrt T : ℝ) : ℂ)⁻¹ * ((Real.sqrt T : ℝ) : ℂ)⁻¹ = ((T⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← sq]
    have : ((Real.sqrt T : ℝ) : ℂ) ^ 2 = (T : ℂ) := by exact_mod_cast Real.sq_sqrt hT.le
    rw [this]; push_cast; rfl
  have hs0 : ((Real.sqrt T : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hT).ne'
  have hint : ∫ x : ℝ, ψ x * ((χ0 x : ℂ) * Complex.exp (-((freq T k * x : ℝ) : ℂ) * Complex.I)) =
      ((Real.sqrt T : ℝ) : ℂ) * cellFourierCoeff T (fun x => (χ0 x : ℂ) * m x) k := by
    unfold cellFourierCoeff
    rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : χ0 x = 0
    · simp [hx]
    · simp only [hψm, hψχ x hx]
      have : -(Complex.I * ((freq T k : ℝ) : ℂ) * (x : ℂ)) =
          -(((freq T k * x : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [this]
      simp only [Complex.ofReal_one]
      ring
  rw [hint] at H
  have H2 := H.mul_left (((Real.sqrt T : ℝ) : ℂ)⁻¹)
  rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul] at H2
  convert H2 using 1
  funext n
  rw [← hsq]
  ring

/-- **Bridge (b).**  The identity `χ₀ m = Q⁻¹[Q,χ₀](χ₁ m)` in tested Fourier-row form:
`(χ₀ m)^_k = Σ_n ((S(ξ_k)-S(ξ_n))/S(ξ_k)) T⁻¹ χ̂₀(ξ_k-ξ_n) (χ₁ m)^_n`, for a continuous `m` that is
`Q`-harmonic on `I ⊇ tsupport χ₀` against compact Gevrey tests, and `χ₁ = 1` on `tsupport χ₀`. -/
theorem commutator_identity_tested {p b σ : ℝ} {sc : ℕ → ℝ} (hp : 0 < p) (hσ1 : 1 ≤ σ)
    (hgap : 2 * σ < p) (hb : 0 < b) (hsc : IsConvexReference p b sc)
    {χ0 χ1 : ℝ → ℝ} (h0 : IsGevrey σ χ0) (hc0 : HasCompactSupport χ0) (h1 : IsGevrey σ χ1)
    {T a : ℝ} (hT : 0 < T) (hsupp0 : tsupport χ0 ⊆ Ioo a (a + T))
    (hsupp1 : tsupport χ1 ⊆ Ioo a (a + T))
    (hone : ∀ x ∈ tsupport χ0, χ1 x = 1) {m : ℝ → ℂ} (hm : Continuous m) {I : Set ℝ}
    (hI : tsupport χ0 ⊆ I)
    (hloc : ∀ h : ℝ → ℝ, IsGevrey σ h → HasCompactSupport h → tsupport h ⊆ I →
      ∫ x : ℝ, m x * ((∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) h x : ℝ) : ℂ) = 0)
    (k : ℤ) :
    HasSum (fun n : ℤ =>
      ((((evenSeries sc (freq T k) - evenSeries sc (freq T n)) / evenSeries sc (freq T k) : ℝ) : ℂ)) *
        ((T⁻¹ : ℝ) : ℂ) * multiplierFT χ0 (freq T k - freq T n) *
        cellFourierCoeff T (fun x => (χ1 x : ℂ) * m x) n)
      (cellFourierCoeff T (fun x => (χ0 x : ℂ) * m x) k) := by
  have hpos : ∀ r, 0 < evenSeries sc r := IsConvexReference.evenSeries_pos hp hsc
  have hχ1c : Continuous χ1 := h1.1.continuous
  have hψc : Continuous (fun x => (χ1 x : ℂ) * m x) :=
    (Complex.continuous_ofReal.comp hχ1c).mul hm
  have hχ1van : ∀ x, x ∉ Ioc a (a + T) → χ1 x = 0 := by
    intro x hx
    by_contra h
    exact hx (Ioo_subset_Ioc_self (hsupp1 (subset_tsupport _ (Function.mem_support.mpr h))))
  have hχ0van : ∀ x, x ∉ Ioc a (a + T) → χ0 x = 0 := by
    intro x hx
    by_contra h
    exact hx (Ioo_subset_Ioc_self (hsupp0 (subset_tsupport _ (Function.mem_support.mpr h))))
  have hψ : ∀ x, x ∉ Ioc a (a + T) → (fun x => (χ1 x : ℂ) * m x) x = 0 :=
    fun x hx => by simp [hχ1van x hx]
  have hmul := hasSum_mult_row hT hψc hψ h0.1.continuous hχ0van
    (fun x hx => hone x (subset_tsupport _ (Function.mem_support.mpr hx))) rfl k
  have htest := hasSum_tested_row hp hσ1 hgap hb hsc h0 hc0 h1 hT hsupp0 hsupp1 hone hm hI hloc
  exact commutator_row_hasSum (S := fun n => evenSeries sc (freq T n))
    (fun n => (hpos _).ne')
    (fun k n => ((T⁻¹ : ℝ) : ℂ) * multiplierFT χ0 (freq T k - freq T n))
    (fun k => cellFourierCoeff T (fun x => (χ0 x : ℂ) * m x) k)
    (fun n => cellFourierCoeff T (fun x => (χ1 x : ℂ) * m x) n)
    (fun k => hasSum_mult_row hT hψc hψ h0.1.continuous hχ0van
      (fun x hx => hone x (subset_tsupport _ (Function.mem_support.mpr hx))) rfl k)
    (fun k => hasSum_tested_row hp hσ1 hgap hb hsc h0 hc0 h1 hT hsupp0 hsupp1 hone hm hI hloc k) k
    |>.congr_fun fun n => by ring

end Rows

end NlsGge.Probability.Lift
