import NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic.KernelScalar
import NlsGge.InfiniteVolume.Fields.Weighted

set_option autoImplicit false

/-!
# MO-15, block W3c (weights): input weights, polynomial absorption, large-`H` kernel

Source: `proof:MO-15`, paragraph "Normalization by the input norms":
* `S(r) ≍ ⟨r⟩^{−α} e^{θ|r|^ρ}` with `ρ = 2/p`, `α = (p−1)/p`, `θ = p b^ρ`; only the LOWER bound
  `S ≥ η F ≥ η c (1+b|r|)^{−α} e^{θ|r|^ρ}` of a convex reference is needed (to divide by the weights),
  giving `(S(r)⟨r⟩^{−2s})^{−1/2} ≤ κ (1+|r|)^{α/2+s} e^{−θ|r|^ρ/2}`;
* "Absorb each unselected polynomial into half of its own negative exponential, at one constant cost
  per slot": `(1+t)^γ ≤ C e^{δ t^ρ}`;
* "Each field magnitude is at most `H`" for a balanced augmented tuple;
* the `H ≥ 1` kernel bound `K_{J,k}(H) ≤ D^{k+1}/k! (1+bH)^{−α} e^{θH^ρ} H^{−k(2−ρ)}`.
-/

noncomputable section
open NlsGge.Signed Finset

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic

/-- Polynomial absorption: `(1+t)^γ ≤ C e^{δ t^ρ}` for `t ≥ 0`. -/
theorem poly_absorb {γ δ ρ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ γ ≤ C * Real.exp (δ * t ^ ρ) := by
  rcases hγ.eq_or_lt with h0 | hγ0
  · refine ⟨1, one_pos, fun t ht => ?_⟩
    rw [← h0, Real.rpow_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  set lam : ℝ := (δ * ρ / γ) ^ ρ⁻¹ with hlam
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos (by positivity) _
  have hlamρ : lam ^ ρ = δ * ρ / γ := Real.rpow_inv_rpow (by positivity) hρ0.ne'
  refine ⟨Real.exp (δ - γ * Real.log lam), Real.exp_pos _, fun t ht => ?_⟩
  have h1t : 0 < 1 + t := by linarith
  have hlog : Real.log (lam * (1 + t)) ≤ (lam * (1 + t)) ^ ρ / ρ :=
    Real.log_le_rpow_div (by positivity) hρ0
  rw [Real.log_mul hlam0.ne' h1t.ne', Real.mul_rpow hlam0.le h1t.le, hlamρ] at hlog
  have hsub : (1 + t) ^ ρ ≤ 1 ^ ρ + t ^ ρ := Real.rpow_add_le_add_rpow zero_le_one ht hρ0.le hρ1
  rw [Real.one_rpow] at hsub
  have hkey : γ * Real.log (1 + t) ≤ δ - γ * Real.log lam + δ * t ^ ρ := by
    have e : δ * ρ / γ * (1 + t) ^ ρ / ρ = δ / γ * (1 + t) ^ ρ := by field_simp
    rw [e] at hlog
    have h2 : γ * (δ / γ * (1 + t) ^ ρ) = δ * (1 + t) ^ ρ := by field_simp
    have h3 : γ * Real.log (1 + t) ≤ γ * (δ / γ * (1 + t) ^ ρ - Real.log lam) :=
      mul_le_mul_of_nonneg_left (by linarith) hγ0.le
    nlinarith
  rw [Real.rpow_def_of_pos h1t, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- In a balanced augmented tuple every field magnitude is at most `H`. -/
theorem abs_le_half_of_balanced {n : ℕ} (q : ℝ) (r : Fin n → ℝ) (hmom : q + ∑ i, r i = 0)
    (i : Fin n) : |r i| ≤ (|q| + ∑ l, |r l|) / 2 := by
  have e1 := add_sum_erase univ r (mem_univ i)
  have e2 := add_sum_erase univ (fun l => |r l|) (mem_univ i)
  have h3 : |∑ l ∈ univ.erase i, r l| ≤ ∑ l ∈ univ.erase i, |r l| := abs_sum_le_sum_abs _ _
  have h4 : r i = -(q + ∑ l ∈ univ.erase i, r l) := by linarith
  have h5 : |r i| ≤ |q| + ∑ l ∈ univ.erase i, |r l| := by
    rw [h4, abs_neg]; exact (abs_add_le _ _).trans (by linarith)
  try simp only at e2
  linarith

theorem abs_q_le_half_of_balanced {n : ℕ} (q : ℝ) (r : Fin n → ℝ) (hmom : q + ∑ i, r i = 0) :
    |q| ≤ (|q| + ∑ l, |r l|) / 2 := by
  have h : q = -∑ i, r i := by linarith
  have h2 : |q| ≤ ∑ l, |r l| := by rw [h, abs_neg]; exact abs_sum_le_sum_abs _ _
  linarith

/-- Inverse square-root input weight: `(S(r)(1+r²)^{−s})^{−1/2} ≤ κ (1+|r|)^{α/2+s} e^{−θ|r|^ρ/2}`. -/
theorem inv_sqrt_weight_le {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs : 0 ≤ s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ r : ℝ,
      (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun r))⁻¹ ≤
        κ * ((1 + |r|) ^ ((p - 1) / p / 2 + s) *
          Real.exp (-(p * b ^ (2 / p) / 2) * |r| ^ (2 / p))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨B_S, η, hSw⟩ := hS
  have hη : 0 < η := hSw.2.1
  obtain ⟨⟨cF, CF, hcF, -, hF⟩, -⟩ := factorial_symbol_estimates hp hb
  set α : ℝ := (p - 1) / p with hα
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hp0.le
  set m : ℝ := max 1 b with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  set K : ℝ := (η * cF)⁻¹ * m ^ α with hK
  have hK0 : 0 < K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK0, fun r => ?_⟩
  set θ : ℝ := p * b ^ (2 / p) with hθ
  set t : ℝ := |r| with ht
  have ht0 : 0 ≤ t := abs_nonneg r
  -- the weight and its lower bound
  have hWdef : (convexSobolevWeight hp0 ⟨B_S, η, hSw⟩ s).toFun r =
      evenSeries sc r * (1 + r ^ 2) ^ (-s) := rfl
  have hX : 0 < (1 + b * t) ^ (-α) * Real.exp (θ * t ^ (2 / p)) := by positivity
  have hexpo : p * (b * |r|) ^ (2 / p) = θ * t ^ (2 / p) := by
    rw [Real.mul_rpow hb.le ht0]; ring
  have hlow : η * cF * ((1 + b * t) ^ (-α) * Real.exp (θ * t ^ (2 / p))) ≤ evenSeries sc r := by
    have h1 := (hF r).1
    rw [hexpo] at h1
    have h2 := hSw.le_evenSeries hp0 r
    calc η * cF * ((1 + b * t) ^ (-α) * Real.exp (θ * t ^ (2 / p)))
        = η * (cF * ((1 + b * t) ^ (-α) * Real.exp (θ * t ^ (2 / p)))) := by ring
      _ ≤ η * factorialSymbol p b r := by gcongr
      _ ≤ evenSeries sc r := h2
  have hr2 : 0 < 1 + r ^ 2 := by positivity
  have hWlow : η * cF * ((1 + b * t) ^ (-α) * Real.exp (θ * t ^ (2 / p))) * (1 + r ^ 2) ^ (-s) ≤
      (convexSobolevWeight (by linarith) ⟨B_S, η, hSw⟩ s).toFun r := by
    rw [hWdef]; gcongr
  have hL0 : 0 < η * cF * ((1 + b * t) ^ (-α) * Real.exp (θ * t ^ (2 / p))) * (1 + r ^ 2) ^ (-s) := by
    positivity
  -- invert
  have hinv : ((convexSobolevWeight (by linarith) ⟨B_S, η, hSw⟩ s).toFun r)⁻¹ ≤
      (η * cF)⁻¹ * ((1 + b * t) ^ α * (1 + r ^ 2) ^ s * Real.exp (-(θ * t ^ (2 / p)))) := by
    refine (inv_anti₀ hL0 hWlow).trans (le_of_eq ?_)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hr2.le, Real.exp_neg]
    field_simp
  -- compare polynomial factors with `(1+t)`
  have hbt : 1 + b * t ≤ m * (1 + t) := by
    have : b ≤ m := le_max_right _ _
    nlinarith
  have hr2t : 1 + r ^ 2 ≤ (1 + t) ^ 2 := by
    have : r ^ 2 = t ^ 2 := by rw [ht, sq_abs]
    nlinarith
  have hpoly : (1 + b * t) ^ α * (1 + r ^ 2) ^ s ≤ m ^ α * ((1 + t) ^ (α / 2 + s)) ^ 2 := by
    have e : ((1 + t) ^ (α / 2 + s)) ^ 2 = (1 + t) ^ α * ((1 + t) ^ 2) ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast (1 + t) 2,
        ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
      congr 1; push_cast; ring
    rw [e]
    calc (1 + b * t) ^ α * (1 + r ^ 2) ^ s ≤ (m * (1 + t)) ^ α * ((1 + t) ^ 2) ^ s := by
          gcongr
      _ = m ^ α * ((1 + t) ^ α * ((1 + t) ^ 2) ^ s) := by
          rw [Real.mul_rpow (by linarith) (by linarith)]; ring
  have hexp2 : Real.exp (-(θ * t ^ (2 / p))) = (Real.exp (-(θ / 2) * t ^ (2 / p))) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  set Y : ℝ := (1 + t) ^ (α / 2 + s) * Real.exp (-(θ / 2) * t ^ (2 / p)) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hsq : ((convexSobolevWeight (by linarith) ⟨B_S, η, hSw⟩ s).toFun r)⁻¹ ≤ (Real.sqrt K * Y) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK0.le]
    refine hinv.trans ?_
    rw [hexp2, hY, hK]
    have hc : 0 ≤ (η * cF)⁻¹ := by positivity
    calc (η * cF)⁻¹ * ((1 + b * t) ^ α * (1 + r ^ 2) ^ s *
          Real.exp (-(θ / 2) * t ^ (2 / p)) ^ 2)
        ≤ (η * cF)⁻¹ * (m ^ α * ((1 + t) ^ (α / 2 + s)) ^ 2 *
          Real.exp (-(θ / 2) * t ^ (2 / p)) ^ 2) := by gcongr
      _ = (η * cF)⁻¹ * m ^ α * ((1 + t) ^ (α / 2 + s) *
          Real.exp (-(θ / 2) * t ^ (2 / p))) ^ 2 := by ring
  rw [← Real.sqrt_inv]
  calc Real.sqrt ((convexSobolevWeight (by linarith) ⟨B_S, η, hSw⟩ s).toFun r)⁻¹
      ≤ Real.sqrt ((Real.sqrt K * Y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt K * Y := Real.sqrt_sq (by positivity)
    _ = Real.sqrt K * ((1 + |r|) ^ ((p - 1) / p / 2 + s) *
          Real.exp (-(p * b ^ (2 / p) / 2) * |r| ^ (2 / p))) := by
        rw [hY, ht, hθ, hα]

/-- Large-`H` kernel: `K_{J,k}(H) ≤ D^{k+1}/k! (1+bH)^{−α} e^{θH^ρ} H^{−k(2−ρ)}` for `H ≥ 1`, `k ≥ 1`. -/
theorem hierKernel_le_large {p b B : ℝ} (hp : 2 < p) (hb : 0 < b) (hB : 0 < B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ a : ℕ → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) →
      ∀ (J k : ℕ), 1 ≤ k → ∀ H : ℝ, 1 ≤ H →
        hierKernel a J k H ≤ D ^ (k + 1) / (k.factorial : ℝ) *
          ((1 + b * H) ^ (-((p - 1) / p)) * Real.exp (p * b ^ (2 / p) * H ^ (2 / p))) *
          H ^ (-((k : ℝ) * (2 - 2 / p))) := by
  obtain ⟨C, hC1, hC⟩ := hierarchy_sum_le_symbol hp hb hB
  obtain ⟨⟨cF, CF, -, hCF, hF⟩, -⟩ := factorial_symbol_estimates hp hb
  set CF' : ℝ := max 1 CF with hCF'
  have hCF1 : 1 ≤ CF' := le_max_left _ _
  refine ⟨16 * C * CF', by nlinarith, fun a ha J k hk H hH => ?_⟩
  have hH0 : 0 < H := by linarith
  have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h1 := hC a ha J k hk H hH0
  set e : ℝ := -((k : ℝ) * (1 - 2 / p)) with he
  have he0 : e ≤ 0 := by
    have : 0 ≤ (k : ℝ) * (1 - 2 / p) := by
      have : 2 / p < 1 := by rw [div_lt_one (by linarith)]; linarith
      have : (0 : ℝ) ≤ k := by positivity
      nlinarith
    linarith
  have hM : (max (max 1 H) ((k : ℝ) ^ (p / 2))) ^ e ≤ H ^ e :=
    Real.rpow_le_rpow_of_nonpos hH0 (le_trans (le_max_right 1 H) (le_max_left _ _)) he0
  set X : ℝ := (1 + b * H) ^ (-((p - 1) / p)) * Real.exp (p * b ^ (2 / p) * H ^ (2 / p)) with hX
  have hFX : factorialSymbol p b H ≤ CF' * X := by
    have h := (hF H).2
    rw [abs_of_pos hH0, Real.mul_rpow hb.le hH0.le] at h
    have hX0 : 0 ≤ X := by positivity
    calc factorialSymbol p b H ≤ CF * X := by rw [hX]; convert h using 3; ring
      _ ≤ CF' * X := by gcongr; exact le_max_right _ _
  have hpow : ((H ^ k)⁻¹ * H ^ e) = H ^ (-((k : ℝ) * (2 - 2 / p))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hH0.le, ← Real.rpow_add hH0]
    congr 1; rw [he]; ring
  have hF0 : 0 ≤ factorialSymbol p b H := factorialSymbol_nonneg H
  have hX0 : 0 ≤ X := by positivity
  have hHe0 : 0 ≤ H ^ e := by positivity
  calc hierKernel a J k H
      ≤ 16 ^ k * ((k.factorial : ℝ) * H ^ k)⁻¹ *
          (C ^ (k + 1) * factorialSymbol p b H * (max (max 1 H) ((k : ℝ) ^ (p / 2))) ^ e) := h1
    _ ≤ 16 ^ k * ((k.factorial : ℝ) * H ^ k)⁻¹ * (C ^ (k + 1) * (CF' * X) * H ^ e) := by
        gcongr
    _ = 16 ^ k * C ^ (k + 1) * CF' / (k.factorial : ℝ) * X * ((H ^ k)⁻¹ * H ^ e) := by
        rw [mul_inv]; ring
    _ ≤ (16 * C * CF') ^ (k + 1) / (k.factorial : ℝ) * X * ((H ^ k)⁻¹ * H ^ e) := by
        gcongr
        rw [mul_pow, mul_pow]
        have h16 : (16 : ℝ) ^ k ≤ 16 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hCF : CF' ≤ CF' ^ (k + 1) := by
          calc CF' = CF' ^ 1 := (pow_one _).symm
            _ ≤ CF' ^ (k + 1) := pow_le_pow_right₀ hCF1 (by omega)
        have hCk : (0 : ℝ) ≤ C ^ (k + 1) := by positivity
        calc 16 ^ k * C ^ (k + 1) * CF' ≤ 16 ^ (k + 1) * C ^ (k + 1) * CF' := by gcongr
          _ ≤ 16 ^ (k + 1) * C ^ (k + 1) * CF' ^ (k + 1) := by gcongr
    _ = (16 * C * CF') ^ (k + 1) / (k.factorial : ℝ) * X * H ^ (-((k : ℝ) * (2 - 2 / p))) := by
        rw [hpow]

end NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
