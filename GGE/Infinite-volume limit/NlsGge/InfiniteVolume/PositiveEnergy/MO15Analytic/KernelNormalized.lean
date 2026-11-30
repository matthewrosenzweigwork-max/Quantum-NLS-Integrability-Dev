import NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic.KernelWeights
import NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic.AugmentedSurplus

set_option autoImplicit false

/-!
# MO-15, block W3c: the normalized kernel (C07-localized-normalized)

Source: `proof:MO-15`, paragraph "Normalization by the input norms".  For a balanced augmented tuple
`q + ∑_i r_i = 0` (`2k+2` field slots, `k ≥ 1`), `H = (|q| + ∑|r_i|)/2`, dividing the hierarchy-summed
inserted-word bound by `∏_i S(r_i)^{1/2}⟨r_i⟩^{−s}` gives, for two distinct field slots `a ≠ b`
(chosen by the augmented surplus),
`K_{J,k}(H) ∏_i w(r_i)^{−1} ≤ C_s^{k+1}/k! · G_k(H) · e^{C₀|q|^ρ} ∏_{i≠a,b} e^{−c|r_i|^ρ}`,
`G_k(H) = H^{−g_k}` for `H ≥ 1` (`g_k = k(2−ρ) − 2s`) and `G_k(H) = 1` for `H ≤ 1`, `C₀ = p b^ρ/2`.
-/

noncomputable section
open NlsGge.Signed Finset

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic

/-- The positive bookkeeping of the `H ≥ 1` normalization. -/
theorem large_assembly {Kern P Dk A E1 Hk κN fa fb FU Etot Eq EU2 CPk EU Zc H2s : ℝ}
    (hKern0 : 0 ≤ Kern) (hP0 : 0 ≤ P) (hDk : 0 ≤ Dk) (hA : 0 ≤ A) (hE1 : 0 ≤ E1) (hHk : 0 ≤ Hk)
    (hκN : 0 ≤ κN) (hfa : 0 ≤ fa) (hfb : 0 ≤ fb) (hFU : 0 ≤ FU) (hEtot : 0 ≤ Etot) (hEq : 0 ≤ Eq)
    (hEU2 : 0 ≤ EU2) (hZc : 0 ≤ Zc) (hH2s : 0 ≤ H2s) (hCPk : 0 ≤ CPk)
    (hK : Kern ≤ Dk * (A * E1) * Hk) (hP : P ≤ κN * (fa * (fb * FU) * Etot))
    (hE : E1 * Etot ≤ Eq * EU2) (hF : FU * EU2 ≤ CPk * EU) (hAf : A * (fa * fb) ≤ Zc * H2s) :
    Kern * P ≤ Dk * κN * Zc * CPk * (H2s * Hk) * Eq * EU := by
  calc Kern * P ≤ (Dk * (A * E1) * Hk) * (κN * (fa * (fb * FU) * Etot)) := by
        gcongr
    _ = Dk * κN * Hk * (A * (fa * fb)) * (E1 * Etot) * FU := by ring
    _ ≤ Dk * κN * Hk * (Zc * H2s) * (Eq * EU2) * FU := by gcongr
    _ = Dk * κN * Hk * Zc * H2s * Eq * (FU * EU2) := by ring
    _ ≤ Dk * κN * Hk * Zc * H2s * Eq * (CPk * EU) := by gcongr
    _ = Dk * κN * Zc * CPk * (H2s * Hk) * Eq * EU := by ring

/-- Splitting a product over `Fin n` at two distinct slots. -/
theorem prod_split_two {n : ℕ} (f : Fin n → ℝ) {i₁ i₂ : Fin n} (h : i₁ ≠ i₂) :
    ∏ i, f i = f i₁ * (f i₂ * ∏ i ∈ (univ.erase i₁).erase i₂, f i) := by
  rw [mul_prod_erase (univ.erase i₁) f (mem_erase.2 ⟨Ne.symm h, mem_univ i₂⟩),
    mul_prod_erase univ f (mem_univ i₁)]

theorem card_erase_two {n : ℕ} {i₁ i₂ : Fin n} (h : i₁ ≠ i₂) :
    ((univ.erase i₁).erase i₂).card = n - 2 := by
  rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm h, mem_univ i₂⟩), card_erase_of_mem (mem_univ i₁),
    card_univ, Fintype.card_fin]
  omega

/-- Exponential part of the normalization, via the augmented surplus. -/
theorem exp_surplus {n : ℕ} {θ ρ c₂ H Q : ℝ} (U : Finset (Fin n)) (x : Fin n → ℝ) (hθ : 0 ≤ θ)
    (hc₂ : c₂ = θ * (2 - 2 ^ ρ) / 2)
    (hsur : 2 * H ^ ρ - ∑ i, x i ≤ Q - (2 - 2 ^ ρ) * ∑ i ∈ U, x i) :
    Real.exp (θ * H ^ ρ) * Real.exp (-(θ / 2) * ∑ i, x i) ≤
      Real.exp (θ / 2 * Q) * ∏ i ∈ U, Real.exp (-c₂ * x i) := by
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hUs : ∑ i ∈ U, -c₂ * x i = -c₂ * ∑ i ∈ U, x i := (mul_sum _ _ _).symm
  rw [hUs, hc₂]
  have h1 := mul_le_mul_of_nonneg_left hsur (by linarith : 0 ≤ θ / 2)
  linear_combination h1

/-- Absorption of the unselected polynomial factors into half of their exponentials. -/
theorem prod_absorb {ι : Type*} (U : Finset ι) (f y : ι → ℝ) {CP c c₂ : ℝ} (hc : c₂ = 2 * c)
    (hf0 : ∀ i ∈ U, 0 ≤ f i) (hCP : ∀ i ∈ U, f i ≤ CP * Real.exp (c * y i)) :
    (∏ i ∈ U, f i) * ∏ i ∈ U, Real.exp (-c₂ * y i) ≤
      CP ^ U.card * ∏ i ∈ U, Real.exp (-c * y i) := by
  rw [← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i hi => mul_nonneg (hf0 i hi) (Real.exp_pos _).le)
    (fun i hi => ?_)
  have h2 : Real.exp (c * y i) * Real.exp (-c₂ * y i) = Real.exp (-c * y i) := by
    rw [← Real.exp_add, hc]; congr 1; ring
  calc f i * Real.exp (-c₂ * y i) ≤ CP * Real.exp (c * y i) * Real.exp (-c₂ * y i) :=
        mul_le_mul_of_nonneg_right (hCP i hi) (Real.exp_pos _).le
    _ = CP * Real.exp (-c * y i) := by rw [mul_assoc, h2]

/-- The two selected polynomial factors against the `(1+bH)^{−α}` prefactor. -/
theorem selected_bound {b H α s γ m' fa fb : ℝ} (hb : 0 < b) (hH1 : 1 ≤ H) (hα0 : 0 ≤ α)
    (hs : 0 ≤ s) (hγ : γ = α / 2 + s) (hm'1 : 1 ≤ m') (hm' : b⁻¹ ≤ m') (hfa0 : 0 ≤ fa)
    (hfb0 : 0 ≤ fb) (hfa : fa ≤ (1 + H) ^ γ) (hfb : fb ≤ (1 + H) ^ γ) :
    (1 + b * H) ^ (-α) * (fa * fb) ≤ (m' ^ α * 2 ^ (2 * s)) * H ^ (2 * s) := by
  have hH0 : 0 ≤ H := by linarith
  have hbH0 : 0 < 1 + b * H := by positivity
  have hff : fa * fb ≤ (1 + H) ^ α * (1 + H) ^ (2 * s) := by
    calc fa * fb ≤ (1 + H) ^ γ * (1 + H) ^ γ := mul_le_mul hfa hfb hfb0 (by positivity)
      _ = (1 + H) ^ α * (1 + H) ^ (2 * s) := by
          rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
          congr 1; rw [hγ]; ring
  have hbH : 1 + H ≤ m' * (1 + b * H) := by
    have h3 : H = b⁻¹ * (b * H) := by field_simp
    have h4 : b⁻¹ * (b * H) ≤ m' * (b * H) :=
      mul_le_mul_of_nonneg_right hm' (mul_nonneg hb.le hH0)
    have h5 : m' * (1 + b * H) = m' + m' * (b * H) := by ring
    rw [h5]; linarith
  have hα1 : (1 + H) ^ α ≤ m' ^ α * (1 + b * H) ^ α := by
    rw [← Real.mul_rpow (by linarith) hbH0.le]
    exact Real.rpow_le_rpow (by linarith) hbH hα0
  have hcancel : (1 + b * H) ^ (-α) * (1 + b * H) ^ α = 1 := by
    rw [← Real.rpow_add hbH0, neg_add_cancel, Real.rpow_zero]
  have h2s : (1 + H) ^ (2 * s) ≤ 2 ^ (2 * s) * H ^ (2 * s) := by
    rw [← Real.mul_rpow (by norm_num) hH0]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
  have hA0 : 0 ≤ (1 + b * H) ^ (-α) := (Real.rpow_pos_of_pos hbH0 _).le
  have hm0 : 0 ≤ m' ^ α * (1 + b * H) ^ α := by positivity
  calc (1 + b * H) ^ (-α) * (fa * fb)
      ≤ (1 + b * H) ^ (-α) * ((1 + H) ^ α * (1 + H) ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left hff hA0
    _ ≤ (1 + b * H) ^ (-α) * ((m' ^ α * (1 + b * H) ^ α) * (2 ^ (2 * s) * H ^ (2 * s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hα1 h2s (by positivity) hm0) hA0
    _ = ((1 + b * H) ^ (-α) * (1 + b * H) ^ α) * (m' ^ α * 2 ^ (2 * s)) * H ^ (2 * s) := by ring
    _ = (m' ^ α * 2 ^ (2 * s)) * H ^ (2 * s) := by rw [hcancel, one_mul]

/-- Constant bookkeeping, large `H`. -/
theorem const_large {DL DS κ κ' CP P' Z Y : ℝ} (k : ℕ) (hDL1 : 1 ≤ DL) (hκ0 : 0 ≤ κ)
    (hκ' : κ ≤ κ') (hCP0 : 0 ≤ CP) (hCP' : CP ≤ P') (hP'1 : 1 ≤ P') (hZ1 : 1 ≤ Z) (hY1 : 1 ≤ Y) :
    DL ^ (k + 1) * κ ^ (2 * k + 2) * Z * CP ^ (2 * k) ≤
      (max DL DS * κ' ^ 2 * Z * P' ^ 2 * Y ^ 2) ^ (k + 1) := by
  have e1 : κ ^ (2 * k + 2) = (κ ^ 2) ^ (k + 1) := by rw [← pow_mul]; ring_nf
  have e2 : (max DL DS * κ' ^ 2 * Z * P' ^ 2 * Y ^ 2) ^ (k + 1) = (max DL DS) ^ (k + 1) *
      (κ' ^ 2) ^ (k + 1) * Z ^ (k + 1) * (P' ^ 2) ^ (k + 1) * (Y ^ 2) ^ (k + 1) := by ring
  rw [e1, e2]
  have hZk : Z ≤ Z ^ (k + 1) := by
    calc Z = Z ^ 1 := (pow_one _).symm
      _ ≤ Z ^ (k + 1) := pow_le_pow_right₀ hZ1 (by omega)
  have hCPk : CP ^ (2 * k) ≤ (P' ^ 2) ^ (k + 1) := by
    rw [← pow_mul]
    calc CP ^ (2 * k) ≤ P' ^ (2 * k) := pow_le_pow_left₀ hCP0 hCP' _
      _ ≤ P' ^ (2 * (k + 1)) := pow_le_pow_right₀ hP'1 (by omega)
  have hY2 : 1 ≤ (Y ^ 2) ^ (k + 1) := one_le_pow₀ (one_le_pow₀ hY1)
  have hDk : DL ^ (k + 1) ≤ (max DL DS) ^ (k + 1) :=
    pow_le_pow_left₀ (by linarith) (le_max_left _ _) _
  have hκk : (κ ^ 2) ^ (k + 1) ≤ (κ' ^ 2) ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hκ0 hκ' _) _
  have h0 : 0 ≤ (max DL DS) ^ (k + 1) * (κ' ^ 2) ^ (k + 1) * Z ^ (k + 1) * (P' ^ 2) ^ (k + 1) := by
    have : 0 ≤ max DL DS := by linarith [le_max_left DL DS]
    have : 0 ≤ Z := by linarith
    positivity
  calc DL ^ (k + 1) * (κ ^ 2) ^ (k + 1) * Z * CP ^ (2 * k)
      ≤ (max DL DS) ^ (k + 1) * (κ' ^ 2) ^ (k + 1) * Z ^ (k + 1) * (P' ^ 2) ^ (k + 1) := by
        have : 0 ≤ Z := by linarith
        gcongr
    _ = (max DL DS) ^ (k + 1) * (κ' ^ 2) ^ (k + 1) * Z ^ (k + 1) * (P' ^ 2) ^ (k + 1) * 1 :=
        (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hY2 h0

/-- Constant bookkeeping, small `H`. -/
theorem const_small {DL DS κ κ' P' Z γ c : ℝ} (k : ℕ) (hDS1 : 1 ≤ DS) (hκ0 : 0 ≤ κ)
    (hκ' : κ ≤ κ') (hP'1 : 1 ≤ P') (hZ1 : 1 ≤ Z) (hc0 : 0 ≤ c) :
    DS ^ (k + 1) * (κ * 2 ^ γ) ^ (2 * k + 2) * Real.exp c ^ (2 * k) ≤
      (max DL DS * κ' ^ 2 * Z * P' ^ 2 * (2 ^ γ * Real.exp c) ^ 2) ^ (k + 1) := by
  have e1 : (κ * 2 ^ γ) ^ (2 * k + 2) = (κ ^ 2) ^ (k + 1) * ((2 ^ γ) ^ 2) ^ (k + 1) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
  have e2 : (max DL DS * κ' ^ 2 * Z * P' ^ 2 * (2 ^ γ * Real.exp c) ^ 2) ^ (k + 1) =
      ((max DL DS) ^ (k + 1) * (κ' ^ 2) ^ (k + 1) * ((2 ^ γ) ^ 2) ^ (k + 1) *
        ((Real.exp c) ^ 2) ^ (k + 1)) * (Z ^ (k + 1) * (P' ^ 2) ^ (k + 1)) := by ring
  have hec : Real.exp c ^ (2 * k) ≤ ((Real.exp c) ^ 2) ^ (k + 1) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (Real.one_le_exp hc0) (by omega)
  have hDk : DS ^ (k + 1) ≤ (max DL DS) ^ (k + 1) :=
    pow_le_pow_left₀ (by linarith) (le_max_right _ _) _
  have hκk : (κ ^ 2) ^ (k + 1) ≤ (κ' ^ 2) ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hκ0 hκ' _) _
  have hZP : 1 ≤ Z ^ (k + 1) * (P' ^ 2) ^ (k + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hZ1) (one_le_pow₀ (one_le_pow₀ hP'1))
  rw [e1, e2]
  have h1 : DS ^ (k + 1) * ((κ ^ 2) ^ (k + 1) * ((2 ^ γ) ^ 2) ^ (k + 1)) * Real.exp c ^ (2 * k) ≤
      (max DL DS) ^ (k + 1) * (κ' ^ 2) ^ (k + 1) * ((2 ^ γ) ^ 2) ^ (k + 1) *
        ((Real.exp c) ^ 2) ^ (k + 1) := by
    have : DS ^ (k + 1) * ((κ ^ 2) ^ (k + 1) * ((2 ^ γ) ^ 2) ^ (k + 1)) * Real.exp c ^ (2 * k) =
        DS ^ (k + 1) * (κ ^ 2) ^ (k + 1) * ((2 ^ γ) ^ 2) ^ (k + 1) * Real.exp c ^ (2 * k) := by ring
    rw [this]
    have : 0 ≤ DS := by linarith
    gcongr
  have h0 : 0 ≤ (max DL DS) ^ (k + 1) * (κ' ^ 2) ^ (k + 1) * ((2 ^ γ) ^ 2) ^ (k + 1) *
      ((Real.exp c) ^ 2) ^ (k + 1) := by
    have : 0 ≤ max DL DS := by linarith [le_max_right DL DS]
    positivity
  exact h1.trans (le_mul_of_one_le_right h0 hZP)

/-- Large-`H` case of the normalization for one balanced tuple, with all constants explicit. -/
theorem normalized_large {p b s κ CP DL c c₂ m' : ℝ} {k : ℕ} {n : ℕ} (hn : n = 2 * k + 2)
    (hp : 2 < p) (hb : 0 < b) (hs : 0 ≤ s) (hκ0 : 0 < κ) (hCP0 : 0 < CP) (hDL0 : 0 ≤ DL)
    (hc₂ : c₂ = p * b ^ (2 / p) * (2 - 2 ^ (2 / p)) / 2) (hc : c₂ = 2 * c)
    (hm'1 : 1 ≤ m') (hm' : b⁻¹ ≤ m')
    (hCP : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ ((p - 1) / p / 2 + s) ≤ CP * Real.exp (c * t ^ (2 / p)))
    (Kern : ℝ) (q : ℝ) (r : Fin n → ℝ) (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ i, w i ≤ κ * ((1 + |r i|) ^ ((p - 1) / p / 2 + s) *
      Real.exp (-(p * b ^ (2 / p) / 2) * |r i| ^ (2 / p))))
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (hsur : 2 * ((|q| + ∑ i, |r i|) / 2) ^ (2 / p) - ∑ i, |r i| ^ (2 / p) ≤
      |q| ^ (2 / p) - (2 - 2 ^ (2 / p)) * ∑ i ∈ (univ.erase i₁).erase i₂, |r i| ^ (2 / p))
    (hH1 : 1 ≤ (|q| + ∑ i, |r i|) / 2) (hKern0 : 0 ≤ Kern)
    (hK : Kern ≤ DL ^ (k + 1) / (k.factorial : ℝ) *
      ((1 + b * ((|q| + ∑ i, |r i|) / 2)) ^ (-((p - 1) / p)) *
        Real.exp (p * b ^ (2 / p) * ((|q| + ∑ i, |r i|) / 2) ^ (2 / p))) *
      ((|q| + ∑ i, |r i|) / 2) ^ (-((k : ℝ) * (2 - 2 / p))))
    (hr_le : ∀ i, |r i| ≤ (|q| + ∑ i, |r i|) / 2) :
    Kern * ∏ i, w i ≤ DL ^ (k + 1) * κ ^ (2 * k + 2) * (m' ^ ((p - 1) / p) * 2 ^ (2 * s)) *
      CP ^ (2 * k) / (k.factorial : ℝ) *
      (((|q| + ∑ i, |r i|) / 2) ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) *
        Real.exp (p * b ^ (2 / p) / 2 * |q| ^ (2 / p)) *
        ∏ i ∈ (univ.erase i₁).erase i₂, Real.exp (-c * |r i| ^ (2 / p))) := by
  subst hn
  set H : ℝ := (|q| + ∑ i, |r i|) / 2 with hH
  set ρ : ℝ := 2 / p with hρ
  set θ : ℝ := p * b ^ ρ with hθ
  set α : ℝ := (p - 1) / p with hα
  set γ : ℝ := α / 2 + s with hγ
  set U : Finset (Fin (2 * k + 2)) := (univ.erase i₁).erase i₂ with hU
  have hp0 : 0 < p := by linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hp0.le
  have hγ0 : 0 ≤ γ := by positivity
  have hHpos : 0 < H := by linarith
  have hcardU : U.card = 2 * k := by rw [hU, card_erase_two hne]; omega
  set f : Fin (2 * k + 2) → ℝ := fun i => (1 + |r i|) ^ γ with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i => by positivity
  -- weights
  have hPle : ∏ i, w i ≤ κ ^ (2 * k + 2) * (f i₁ * (f i₂ * ∏ i ∈ U, f i) *
      Real.exp (-(θ / 2) * ∑ i, |r i| ^ ρ)) := by
    calc ∏ i, w i ≤ ∏ i, (κ * (f i * Real.exp (-(θ / 2) * |r i| ^ ρ))) :=
          Finset.prod_le_prod₀ (fun i _ => hw0 i) (fun i _ => hw i)
      _ = κ ^ (2 * k + 2) * ((∏ i, f i) * ∏ i, Real.exp (-(θ / 2) * |r i| ^ ρ)) := by
          rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ = κ ^ (2 * k + 2) * (f i₁ * (f i₂ * ∏ i ∈ U, f i) *
          Real.exp (-(θ / 2) * ∑ i, |r i| ^ ρ)) := by
          rw [← prod_split_two f hne, mul_sum, Real.exp_sum]
  have hE := exp_surplus (θ := θ) (c₂ := c₂) U (fun i => |r i| ^ ρ) hθ0 hc₂ hsur
  have hF := prod_absorb U f (fun i => |r i| ^ ρ) hc (fun i _ => hf0 i)
    (fun i _ => hCP (|r i|) (abs_nonneg _))
  rw [hcardU] at hF
  have hAf := selected_bound (γ := γ) (fa := f i₁) (fb := f i₂) hb hH1 hα0 hs rfl hm'1 hm'
    (hf0 i₁) (hf0 i₂)
    (Real.rpow_le_rpow (by positivity) (by linarith [hr_le i₁]) hγ0)
    (Real.rpow_le_rpow (by positivity) (by linarith [hr_le i₂]) hγ0)
  have hmain := large_assembly hKern0 (prod_nonneg fun i _ => hw0 i)
    (div_nonneg (pow_nonneg hDL0 _) (Nat.cast_nonneg _)) (Real.rpow_pos_of_pos (by positivity) _).le (Real.exp_pos _).le
    (Real.rpow_pos_of_pos hHpos _).le (by positivity) (hf0 i₁) (hf0 i₂)
    (prod_nonneg fun i _ => hf0 i) (Real.exp_pos _).le (Real.exp_pos _).le
    (prod_nonneg fun i _ => (Real.exp_pos _).le) (by positivity)
    (Real.rpow_pos_of_pos hHpos _).le (by positivity)
    hK hPle hE hF hAf
  have hpw : H ^ (2 * s) * H ^ (-((k : ℝ) * (2 - ρ))) = H ^ (-((k : ℝ) * (2 - ρ) - 2 * s)) := by
    rw [← Real.rpow_add hHpos]; congr 1; ring
  have hq : θ / 2 * |q| ^ ρ = p * b ^ ρ / 2 * |q| ^ ρ := by rw [hθ]
  rw [hpw, hq] at hmain
  refine hmain.trans (le_of_eq ?_)
  ring

/-- Small-`H` case. -/
theorem normalized_small {p s κ DS c Cs : ℝ} {k : ℕ} {n : ℕ} (hn : n = 2 * k + 2)
    (hp : 2 < p) (hs : 0 ≤ s) (hκ0 : 0 < κ) (hc0 : 0 ≤ c) (Kern : ℝ) (q : ℝ) (r : Fin n → ℝ)
    (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (b : ℝ) (hb : 0 < b)
    (hw : ∀ i, w i ≤ κ * ((1 + |r i|) ^ ((p - 1) / p / 2 + s) *
      Real.exp (-(p * b ^ (2 / p) / 2) * |r i| ^ (2 / p))))
    (i₁ i₂ : Fin n) (hne : i₁ ≠ i₂) (hH1 : (|q| + ∑ i, |r i|) / 2 ≤ 1) (hKern0 : 0 ≤ Kern)
    (hK : Kern ≤ DS ^ (k + 1) / (k.factorial : ℝ))
    (hr_le : ∀ i, |r i| ≤ (|q| + ∑ i, |r i|) / 2)
    (hconst : DS ^ (k + 1) * (κ * 2 ^ ((p - 1) / p / 2 + s)) ^ (2 * k + 2) *
      Real.exp c ^ (2 * k) ≤ Cs ^ (k + 1)) :
    Kern * ∏ i, w i ≤ Cs ^ (k + 1) / (k.factorial : ℝ) * 1 *
        Real.exp (p * b ^ (2 / p) / 2 * |q| ^ (2 / p)) *
        ∏ i ∈ (univ.erase i₁).erase i₂, Real.exp (-c * |r i| ^ (2 / p)) := by
  subst hn
  have hp0 : 0 < p := by linarith
  set ρ : ℝ := 2 / p with hρ
  have hρ0 : 0 < ρ := by positivity
  set γ : ℝ := (p - 1) / p / 2 + s with hγ
  have hγ0 : 0 ≤ γ := by
    have : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
    positivity
  set U : Finset (Fin (2 * k + 2)) := (univ.erase i₁).erase i₂ with hU
  have hcardU : U.card = 2 * k := by rw [hU, card_erase_two hne]; omega
  have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hslot : ∀ i, w i ≤ κ * 2 ^ γ := by
    intro i
    refine (hw i).trans (mul_le_mul_of_nonneg_left ?_ hκ0.le)
    have hf2 : (1 + |r i|) ^ γ ≤ 2 ^ γ :=
      Real.rpow_le_rpow (by positivity) (by linarith [hr_le i]) hγ0
    have he1 : Real.exp (-(p * b ^ ρ / 2) * |r i| ^ ρ) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have h1 : 0 ≤ |r i| ^ ρ := by positivity
      have h2 : 0 ≤ p * b ^ ρ / 2 := by positivity
      have := mul_nonneg h2 h1
      linarith
    calc (1 + |r i|) ^ γ * Real.exp (-(p * b ^ ρ / 2) * |r i| ^ ρ) ≤ 2 ^ γ * 1 :=
          mul_le_mul hf2 he1 (Real.exp_pos _).le (by positivity)
      _ = 2 ^ γ := mul_one _
  have hPle : ∏ i, w i ≤ (κ * 2 ^ γ) ^ (2 * k + 2) := by
    calc ∏ i, w i ≤ ∏ _i : Fin (2 * k + 2), (κ * 2 ^ γ) :=
          Finset.prod_le_prod₀ (fun i _ => hw0 i) (fun i _ => hslot i)
      _ = (κ * 2 ^ γ) ^ (2 * k + 2) := by rw [prod_const, card_univ, Fintype.card_fin]
  have hins : 1 ≤ Real.exp c ^ (2 * k) * ∏ i ∈ U, Real.exp (-c * |r i| ^ ρ) := by
    have hpc : Real.exp c ^ (2 * k) = ∏ _i ∈ U, Real.exp c := by rw [prod_const, hcardU]
    rw [hpc, ← prod_mul_distrib]
    have h1 : ∏ _i ∈ U, (1 : ℝ) ≤ ∏ i ∈ U, (Real.exp c * Real.exp (-c * |r i| ^ ρ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => ?_)
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have : |r i| ^ ρ ≤ 1 := Real.rpow_le_one (abs_nonneg _) (by linarith [hr_le i]) hρ0.le
      nlinarith
    simpa using h1
  have hEq1 : 1 ≤ Real.exp (p * b ^ ρ / 2 * |q| ^ ρ) := Real.one_le_exp (by positivity)
  set X : ℝ := DS ^ (k + 1) / (k.factorial : ℝ) * (κ * 2 ^ γ) ^ (2 * k + 2) with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ DS ^ (k + 1) / (k.factorial : ℝ) := le_trans hKern0 hK
    positivity
  calc Kern * ∏ i, w i ≤ X := mul_le_mul hK hPle (prod_nonneg fun i _ => hw0 i) (le_trans hKern0 hK)
    _ ≤ X * (Real.exp c ^ (2 * k) * ∏ i ∈ U, Real.exp (-c * |r i| ^ ρ)) *
          Real.exp (p * b ^ ρ / 2 * |q| ^ ρ) := by
        have h1 := le_mul_of_one_le_right hX0 hins
        exact h1.trans (le_mul_of_one_le_right (le_trans hX0 h1) hEq1)
    _ = (DS ^ (k + 1) * (κ * 2 ^ γ) ^ (2 * k + 2) * Real.exp c ^ (2 * k)) / (k.factorial : ℝ) *
          (Real.exp (p * b ^ ρ / 2 * |q| ^ ρ) * ∏ i ∈ U, Real.exp (-c * |r i| ^ ρ)) := by
        rw [hX]; ring
    _ ≤ Cs ^ (k + 1) / (k.factorial : ℝ) *
          (Real.exp (p * b ^ ρ / 2 * |q| ^ ρ) * ∏ i ∈ U, Real.exp (-c * |r i| ^ ρ)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hconst hk0.le)
          (mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ => (Real.exp_pos _).le))
    _ = _ := by ring

/-- **Normalized kernel (C07-localized-normalized).** -/
theorem normalized_kernel {p b B : ℝ} (hp : 2 < p) (hb : 0 < b) (hB : 0 < B) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs : 0 ≤ s) :
    ∃ Cs c : ℝ, 1 ≤ Cs ∧ 0 < c ∧ ∀ a : ℕ → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) →
      ∀ (J k : ℕ), 1 ≤ k → ∀ (q : ℝ) (r : Fin (2 * k + 2) → ℝ), q + ∑ i, r i = 0 →
        ∃ i₁ i₂ : Fin (2 * k + 2), i₁ ≠ i₂ ∧
          hierKernel a J k ((|q| + ∑ i, |r i|) / 2) *
              ∏ i, (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (r i)))⁻¹ ≤
            Cs ^ (k + 1) / (k.factorial : ℝ) *
              (if 1 ≤ (|q| + ∑ i, |r i|) / 2 then
                ((|q| + ∑ i, |r i|) / 2) ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) else 1) *
              Real.exp (p * b ^ (2 / p) / 2 * |q| ^ (2 / p)) *
              ∏ i ∈ (univ.erase i₁).erase i₂, Real.exp (-c * |r i| ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  have hρ0 : 0 < 2 / p := by positivity
  have hρ1 : 2 / p < 1 := by rw [div_lt_one hp0]; exact hp
  have hα0 : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
  have hγ0 : 0 ≤ (p - 1) / p / 2 + s := by positivity
  have h2ρ : (2 : ℝ) ^ (2 / p) < 2 := by
    calc (2 : ℝ) ^ (2 / p) < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hρ1
      _ = 2 := Real.rpow_one 2
  set c₂ : ℝ := p * b ^ (2 / p) * (2 - 2 ^ (2 / p)) / 2 with hc₂
  have hc₂0 : 0 < c₂ := by
    have : 0 < 2 - (2 : ℝ) ^ (2 / p) := by linarith
    positivity
  set c : ℝ := c₂ / 2 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨κ, hκ0, hκ⟩ := inv_sqrt_weight_le hp hb hS hs
  obtain ⟨CP, hCP0, hCP⟩ := poly_absorb hγ0 hc0 hρ0 hρ1.le
  obtain ⟨DL, hDL1, hDL⟩ := hierKernel_le_large hp hb hB
  obtain ⟨DS, hDS1, hDS⟩ := hierKernel_le_small (B := B) (b := b) hp
  set κ' : ℝ := max 1 κ with hκ'
  set P' : ℝ := max 1 CP with hP'
  set m' : ℝ := max 1 b⁻¹ with hm'
  set Z : ℝ := m' ^ ((p - 1) / p) * 2 ^ (2 * s) with hZ
  set Y : ℝ := 2 ^ ((p - 1) / p / 2 + s) * Real.exp c with hY
  have hκ'1 : 1 ≤ κ' := le_max_left _ _
  have hP'1 : 1 ≤ P' := le_max_left _ _
  have hm'1 : 1 ≤ m' := le_max_left _ _
  have hZ1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hm'1 hα0)
    (Real.one_le_rpow (by norm_num) (by positivity))
  have hY1 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hγ0)
    (Real.one_le_exp hc0.le)
  set Cs : ℝ := max DL DS * κ' ^ 2 * Z * P' ^ 2 * Y ^ 2 with hCs
  have hD1 : 1 ≤ max DL DS := le_trans hDL1 (le_max_left _ _)
  have hCs1 : 1 ≤ Cs :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1 (one_le_pow₀ hκ'1))
        hZ1) (one_le_pow₀ hP'1)) (one_le_pow₀ hY1)
  refine ⟨Cs, c, hCs1, hc0, fun a ha J k hk q r hmom => ?_⟩
  have hH0 : 0 ≤ (|q| + ∑ i, |r i|) / 2 := by positivity
  have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  obtain ⟨i₁, i₂, hne, hsur⟩ := augmented_surplus (n := 2 * k + 2) (by omega) hρ0 hρ1.le q r hmom
  refine ⟨i₁, i₂, hne, ?_⟩
  have hr_le := abs_le_half_of_balanced q r hmom
  have hw0 : ∀ i, 0 ≤ (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (r i)))⁻¹ :=
    fun i => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hKern0 := hierKernel_nonneg (fun j => (ha j).1) J k hH0
  by_cases hH1 : 1 ≤ (|q| + ∑ i, |r i|) / 2
  · rw [if_pos hH1]
    have h := normalized_large (k := k) rfl hp hb hs hκ0 hCP0 (by linarith) hc₂ (by rw [hc]; ring) hm'1
      (le_max_right _ _) hCP _ q r _ hw0 (fun i => hκ (r i)) hne hsur hH1 hKern0
      (hDL a ha J k hk _ hH1) hr_le
    have hconst := const_large (DS := DS) (Y := Y) k hDL1 hκ0.le (le_max_right 1 κ) hCP0.le
      (le_max_right 1 CP) hP'1 hZ1 hY1
    refine h.trans ?_
    have hrest : 0 ≤ ((|q| + ∑ i, |r i|) / 2) ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) *
        Real.exp (p * b ^ (2 / p) / 2 * |q| ^ (2 / p)) *
        ∏ i ∈ (univ.erase i₁).erase i₂, Real.exp (-c * |r i| ^ (2 / p)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hH0 _) (Real.exp_pos _).le)
        (prod_nonneg fun i _ => (Real.exp_pos _).le)
    calc DL ^ (k + 1) * κ ^ (2 * k + 2) * Z * CP ^ (2 * k) / (k.factorial : ℝ) *
          (((|q| + ∑ i, |r i|) / 2) ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) *
          Real.exp (p * b ^ (2 / p) / 2 * |q| ^ (2 / p)) *
          ∏ i ∈ (univ.erase i₁).erase i₂, Real.exp (-c * |r i| ^ (2 / p)))
        ≤ Cs ^ (k + 1) / (k.factorial : ℝ) *
          (((|q| + ∑ i, |r i|) / 2) ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) *
          Real.exp (p * b ^ (2 / p) / 2 * |q| ^ (2 / p)) *
          ∏ i ∈ (univ.erase i₁).erase i₂, Real.exp (-c * |r i| ^ (2 / p))) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hconst hk0.le) hrest
      _ = _ := by ring
  · rw [if_neg hH1]
    have hH1' : (|q| + ∑ i, |r i|) / 2 ≤ 1 := le_of_lt (not_le.1 hH1)
    exact normalized_small (k := k) rfl hp hs hκ0 hc0.le _ q r _ hw0 b hb (fun i => hκ (r i)) i₁ i₂
      hne hH1' hKern0 (hDS a ha J k _ hH0 hH1').2 hr_le
      (const_small (DL := DL) (P' := P') (Z := Z) k hDS1 hκ0.le (le_max_right 1 κ) hP'1 hZ1 hc0.le)

end NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
