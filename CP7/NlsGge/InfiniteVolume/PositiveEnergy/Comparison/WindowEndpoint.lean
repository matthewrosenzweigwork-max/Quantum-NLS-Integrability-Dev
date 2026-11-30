import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.Spatial
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.FiniteDomain
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.IndividualNorms
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.GlobalRecurrence

/-!
# MO-12: uniform endpoint bound on a square-root window (`thm:MO-12`)

Export `NlsGge.InfiniteVolume.PositiveEnergy.sqrt_window_endpoint_control`

the exact ratio bounds `A_j ≤ exp(p/(2j))` and `R_j ≤ b/j`, the explicit barrier
`h_j = exp(K (j-l)(r-j)/l)` with `K = (c + p/2)/2`, `c = 6λb + 1`, and the interior-maximum argument for
`V_j / h_j` on `[l, r]`.  The constant `C₀ = exp(K D₀²)²` and the threshold `L₀` depend only on
`p, b, λ, D₀`.  (The numeric constants differ from the source's display, see `log.md`; the source's
barrier and maximum principle are used unchanged.)  No `sorry`.
-/
set_option autoImplicit false

noncomputable section
open scoped ContDiff ENNReal NNReal
open MeasureTheory NlsGge.Hierarchy.Positive

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- The barrier exponent `K (j-l)(r-j)/l`. -/
def gbar (K : ℝ) (l r j : ℕ) : ℝ := K * ((j : ℝ) - l) * ((r : ℝ) - j) / l

lemma ratioR_le_inv {p a b : ℝ} (hb : 0 < b) (hp : 2 ≤ p) (ha : 0 ≤ a) (k : ℕ) :
    Real.sqrt (Comparison.energyWeight p a b (k + 1) / Comparison.energyWeight p a b k) ≤
      b / ((k : ℝ) + 1) := by
  rw [Comparison.energyRatioR_eq hb k]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h1 : ((k : ℝ) + 1) ^ (-(p / 2)) ≤ ((k : ℝ) + 1) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  rw [Real.rpow_neg_one] at h1
  have h2 : (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (a / 2) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by rw [div_le_one (by positivity)]; linarith) (by positivity)
  have h1' : 0 ≤ ((k : ℝ) + 1) ^ (-(p / 2)) := by positivity
  have h2' : 0 ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (a / 2) := by positivity
  calc b * ((k : ℝ) + 1) ^ (-(p / 2)) * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (a / 2)
      ≤ b * ((k : ℝ) + 1)⁻¹ * 1 := by gcongr
    _ = b / ((k : ℝ) + 1) := by rw [mul_one, div_eq_mul_inv]

lemma interior_contra {α β V0 V1 V2 h0 h1 h2 m : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV0 : 0 ≤ V0)
    (hV1 : 0 ≤ V1) (hV2 : 0 ≤ V2) (hm : 0 < m) (hh0 : 0 < h0) (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hrec : V1 ^ 2 ≤ α * V0 * V2 + β * V0 * V1) (b0 : V0 ≤ m * h0) (b2 : V2 ≤ m * h2)
    (e1 : V1 = m * h1) (hbar : α * h0 * h2 + β * h0 * h1 < h1 ^ 2) : False := by
  have t1 : V0 * V2 ≤ (m * h0) * (m * h2) := mul_le_mul b0 b2 hV2 (by positivity)
  have t2 : V0 * V1 ≤ (m * h0) * (m * h1) := mul_le_mul b0 e1.le hV1 (by positivity)
  have h3 : V1 ^ 2 ≤ α * ((m * h0) * (m * h2)) + β * ((m * h0) * (m * h1)) :=
    calc V1 ^ 2 ≤ α * V0 * V2 + β * V0 * V1 := hrec
      _ = α * (V0 * V2) + β * (V0 * V1) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left t1 hα) (mul_le_mul_of_nonneg_left t2 hβ)
  rw [e1] at h3
  have hm2 : 0 < m ^ 2 := by positivity
  have h4 : m ^ 2 * h1 ^ 2 ≤ m ^ 2 * (α * h0 * h2 + β * h0 * h1) :=
    calc m ^ 2 * h1 ^ 2 = (m * h1) ^ 2 := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_left h4 hm2
  linarith

lemma barrier_lt {p b lam D K c : ℝ} (hb : 0 < b) (hlam : 0 < lam)
    (hc : c = 6 * lam * b + 1) (hK : K = (c + p / 2) / 2) (hK0 : 0 ≤ K)
    {l r k : ℕ} (hl1 : (1 : ℝ) ≤ l) (hlc : 6 * lam * b * c < l) (hKD : K * D ≤ Real.sqrt l)
    (hd : (r : ℝ) - l ≤ D * Real.sqrt l) (hlk : l ≤ k) (hkr : k + 1 < r) :
    Real.exp (p / (2 * l)) * Real.exp (gbar K l r k) * Real.exp (gbar K l r (k + 2)) +
        (2 * lam * b / l) * Real.exp (gbar K l r k) * Real.exp (gbar K l r (k + 1)) <
      Real.exp (gbar K l r (k + 1)) ^ 2 := by
  have hl0 : (0 : ℝ) < l := by linarith
  have hkr' : (k : ℝ) + 1 < r := by exact_mod_cast hkr
  have hc0 : 0 < c := by rw [hc]; positivity
  set g1 := gbar K l r (k + 1) with hg1
  have E1 : p / (2 * l) + gbar K l r k + gbar K l r (k + 2) = 2 * g1 - c / l := by
    simp only [gbar, hg1]; push_cast
    rw [hK]; field_simp; ring
  have E2 : gbar K l r k + g1 = 2 * g1 + K * (2 * (k : ℝ) + 1 - l - r) / l := by
    simp only [gbar, hg1]; push_cast; field_simp; ring
  have s1 : 2 * (k : ℝ) + 1 - l - r ≤ (r : ℝ) - l := by linarith
  have s2 : K * (2 * (k : ℝ) + 1 - l - r) ≤ (l : ℝ) :=
    calc K * (2 * (k : ℝ) + 1 - l - r) ≤ K * ((r : ℝ) - l) := mul_le_mul_of_nonneg_left s1 hK0
      _ ≤ K * (D * Real.sqrt l) := mul_le_mul_of_nonneg_left hd hK0
      _ = (K * D) * Real.sqrt l := by ring
      _ ≤ Real.sqrt l * Real.sqrt l := mul_le_mul_of_nonneg_right hKD (Real.sqrt_nonneg _)
      _ = l := Real.mul_self_sqrt hl0.le
  have hδ : K * (2 * (k : ℝ) + 1 - l - r) / l ≤ 1 := (div_le_one hl0).2 s2
  set δ := K * (2 * (k : ℝ) + 1 - l - r) / l with hδdef
  have X1 : Real.exp (p / (2 * l)) * Real.exp (gbar K l r k) * Real.exp (gbar K l r (k + 2)) =
      Real.exp (2 * g1) * Real.exp (-(c / l)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1 <;> linarith [E1]
  have X2 : Real.exp (gbar K l r k) * Real.exp g1 = Real.exp (2 * g1) * Real.exp δ := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1 <;> linarith [E2]
  have hsq : Real.exp g1 ^ 2 = Real.exp (2 * g1) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have Y : Real.exp (p / (2 * l)) * Real.exp (gbar K l r k) * Real.exp (gbar K l r (k + 2)) +
        (2 * lam * b / l) * Real.exp (gbar K l r k) * Real.exp g1 =
      Real.exp (2 * g1) * (Real.exp (-(c / l)) + (2 * lam * b / l) * Real.exp δ) := by
    calc _ = (Real.exp (p / (2 * l)) * Real.exp (gbar K l r k) * Real.exp (gbar K l r (k + 2))) +
          (2 * lam * b / l) * (Real.exp (gbar K l r k) * Real.exp g1) := by ring
      _ = _ := by rw [X1, X2]; ring
  rw [Y, hsq]
  refine mul_lt_of_lt_one_right (Real.exp_pos _) ?_
  have hexp1 : Real.exp (-(c / l)) ≤ l / (l + c) := by
    have h := Real.add_one_le_exp (c / l)
    rw [Real.exp_neg]
    have hpos : 0 < c / l + 1 := by positivity
    calc (Real.exp (c / l))⁻¹ ≤ (c / l + 1)⁻¹ := inv_anti₀ hpos h
      _ = l / (l + c) := by field_simp; ring
  have hexp2 : Real.exp δ ≤ 3 :=
    (Real.exp_le_exp.2 hδ).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hβ : 0 ≤ 2 * lam * b / l := by positivity
  have key : (l : ℝ) / (l + c) + 6 * lam * b / l < 1 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_lt_one (by positivity)]
    subst hc
    nlinarith [hlc]
  calc Real.exp (-(c / l)) + (2 * lam * b / l) * Real.exp δ
      ≤ (l : ℝ) / (l + c) + (2 * lam * b / l) * 3 :=
        add_le_add hexp1 (mul_le_mul_of_nonneg_left hexp2 hβ)
    _ = (l : ℝ) / (l + c) + 6 * lam * b / l := by ring
    _ < 1 := key

theorem sqrt_window_endpoint_control {p b lam D₀ : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (hlam : 0 < lam)
    (hD₀ : 0 < D₀) :
    ∃ (L₀ : ℕ) (C₀ : ℝ), 1 ≤ L₀ ∧ ∀ a : ℝ, 0 ≤ a → ∀ (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
      ∀ hfin : (∀ j : ℕ, weight p a b j * weightedIntegral lam y u j < ⊤),
      ∀ l r : ℕ, L₀ ≤ l → l < r → (r : ℝ) - l ≤ D₀ * Real.sqrt l →
        ∀ j : ℕ, l ≤ j → j ≤ r →
          weightedQFin p a b lam y u j (hfin j) ≤
            C₀ * (weightedQFin p a b lam y u l (hfin l) + weightedQFin p a b lam y u r (hfin r)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 6 * lam * b + 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (c + p / 2) / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨⌈6 * lam * b * c + 1 + (K * D₀) ^ 2⌉₊ + 1, Real.exp (K * D₀ ^ 2) ^ 2, by omega, ?_⟩
  intro a ha u y hu hfin l r hL hlr hd j hlj hjr
  have hlR : 6 * lam * b * c + 1 + (K * D₀) ^ 2 < (l : ℝ) := by
    have h1 := Nat.le_ceil (6 * lam * b * c + 1 + (K * D₀) ^ 2)
    have h2 : ((⌈6 * lam * b * c + 1 + (K * D₀) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast hL
    push_cast at h2; linarith
  have hq : 0 ≤ 6 * lam * b * c := by positivity
  have hlc : 6 * lam * b * c < l := by nlinarith [sq_nonneg (K * D₀)]
  have hl1 : (1 : ℝ) ≤ l := by nlinarith [sq_nonneg (K * D₀)]
  have hl0 : (0 : ℝ) < l := by linarith
  have hl1' : 1 ≤ l := by exact_mod_cast hl1
  have hKD : K * D₀ ≤ Real.sqrt l :=
    calc K * D₀ = Real.sqrt ((K * D₀) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt l := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (K * D₀)])
  obtain ⟨V, hVdef⟩ : ∃ V : ℕ → ℝ, ∀ i, V i = weightedVFin p a b lam y u i (hfin i) :=
    ⟨fun i => weightedVFin p a b lam y u i (hfin i), fun _ => rfl⟩
  have hV0 : ∀ i, 0 ≤ V i := fun i => by rw [hVdef]; exact Real.sqrt_nonneg _
  have hQ : ∀ i, weightedQFin p a b lam y u i (hfin i) = V i ^ 2 := fun i => by
    rw [hVdef]; unfold weightedVFin
    rw [Real.sq_sqrt]; unfold weightedQFin; exact ENNReal.toReal_nonneg
  have hrec : ∀ k : ℕ, l ≤ k →
      V (k + 1) ^ 2 ≤ Real.exp (p / (2 * l)) * V k * V (k + 2) + (2 * lam * b / l) * V k * V (k + 1) := by
    intro k hk
    have h := weighted_grade_recurrence hp hb ha hlam u hu y hfin k
    rw [← hVdef (k + 1), ← hVdef k, ← hVdef (k + 2)] at h
    have hlk : (l : ℝ) ≤ k := by exact_mod_cast hk
    have hA : Comparison.energyWeight p a b (k + 1) /
          Real.sqrt (Comparison.energyWeight p a b k * Comparison.energyWeight p a b (k + 2)) ≤
        Real.exp (p / (2 * l)) :=
      (Comparison.energyRatio_le_exp hb ha hp0.le k).trans (Real.exp_le_exp.2
        (div_le_div_of_nonneg_left hp0.le (by positivity) (by linarith)))
    have hR : Real.sqrt (Comparison.energyWeight p a b (k + 1) / Comparison.energyWeight p a b k) ≤
        b / l :=
      (ratioR_le_inv hb hp ha k).trans (div_le_div_of_nonneg_left hb.le hl0 (by linarith))
    have n0 := hV0 k
    have n1 := hV0 (k + 1)
    have n2 := hV0 (k + 2)
    calc V (k + 1) ^ 2 ≤ _ := h
      _ ≤ Real.exp (p / (2 * l)) * V k * V (k + 2) + 2 * lam * (b / l) * V k * V (k + 1) := by
        gcongr
      _ = _ := by ring
  -- barrier and interior maximum
  have hS : (Finset.Icc l r).Nonempty := ⟨l, Finset.mem_Icc.2 ⟨le_rfl, hlr.le⟩⟩
  obtain ⟨js, hjs, hmax⟩ := Finset.exists_max_image (Finset.Icc l r)
    (fun i => V i / Real.exp (gbar K l r i)) hS
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = V js / Real.exp (gbar K l r js) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact div_nonneg (hV0 _) (Real.exp_pos _).le
  have hle : ∀ i ∈ Finset.Icc l r, V i ≤ m * Real.exp (gbar K l r i) := by
    intro i hi
    have := hmax i hi
    rw [← hm] at this
    exact (div_le_iff₀ (Real.exp_pos _)).1 this
  have g0l : gbar K l r l = 0 := by simp [gbar]
  have g0r : gbar K l r r = 0 := by simp [gbar]
  have hend : m ≤ max (V l) (V r) := by
    have hjs' := Finset.mem_Icc.1 hjs
    rcases eq_or_lt_of_le hjs'.1 with h1 | h1
    · rw [hm, ← h1, g0l, Real.exp_zero, div_one]; exact le_max_left _ _
    rcases eq_or_lt_of_le hjs'.2 with h2 | h2
    · rw [hm, h2, g0r, Real.exp_zero, div_one]; exact le_max_right _ _
    by_cases hm00 : m = 0
    · rw [hm00]; exact le_max_of_le_left (hV0 l)
    exfalso
    have hmpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm00)
    obtain ⟨k, hk⟩ : ∃ k, js = k + 1 := ⟨js - 1, by omega⟩
    subst hk
    have hlk : l ≤ k := by omega
    have hkr : k + 1 < r := h2
    have hdD : (r : ℝ) - l ≤ D₀ * Real.sqrt l := hd
    refine interior_contra (α := Real.exp (p / (2 * l))) (β := 2 * lam * b / l)
      (Real.exp_pos _).le (by positivity) (hV0 k) (hV0 _) (hV0 (k + 2)) hmpos (Real.exp_pos _)
      (Real.exp_pos _) (Real.exp_pos _) (hrec k hlk)
      (hle k (Finset.mem_Icc.2 ⟨hlk, by omega⟩)) (hle (k + 2) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
      ?_ (barrier_lt hb hlam hc hK hK0.le hl1 hlc hKD hdD hlk hkr)
    rw [hm]; field_simp
  have hbound : ∀ i, l ≤ i → i ≤ r → Real.exp (gbar K l r i) ≤ Real.exp (K * D₀ ^ 2) := by
    intro i hli hir
    apply Real.exp_le_exp.2
    have hli' : (l : ℝ) ≤ i := by exact_mod_cast hli
    have hir' : (i : ℝ) ≤ r := by exact_mod_cast hir
    have hlr' : (l : ℝ) < r := by exact_mod_cast hlr
    have h1 : ((i : ℝ) - l) * ((r : ℝ) - i) ≤ D₀ ^ 2 * l :=
      calc ((i : ℝ) - l) * ((r : ℝ) - i) ≤ ((r : ℝ) - l) * ((r : ℝ) - l) :=
            mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        _ ≤ (D₀ * Real.sqrt l) * (D₀ * Real.sqrt l) :=
            mul_le_mul hd hd (by linarith) (by positivity)
        _ = D₀ ^ 2 * l := by
            have := Real.mul_self_sqrt hl0.le
            nlinarith [this]
    unfold gbar
    rw [div_le_iff₀ hl0]
    nlinarith [mul_le_mul_of_nonneg_left h1 hK0.le]
  have hVj : V j ≤ max (V l) (V r) * Real.exp (K * D₀ ^ 2) :=
    calc V j ≤ m * Real.exp (gbar K l r j) := hle j (Finset.mem_Icc.2 ⟨hlj, hjr⟩)
      _ ≤ max (V l) (V r) * Real.exp (K * D₀ ^ 2) :=
        mul_le_mul hend (hbound j hlj hjr) (Real.exp_pos _).le
          (le_max_of_le_left (hV0 l))
  rw [hQ, hQ, hQ]
  have hM : max (V l) (V r) ^ 2 ≤ V l ^ 2 + V r ^ 2 := by
    rcases le_total (V l) (V r) with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (V l)]
    · rw [max_eq_left h]; nlinarith [sq_nonneg (V r)]
  have hMn : 0 ≤ max (V l) (V r) := le_max_of_le_left (hV0 l)
  calc V j ^ 2 ≤ (max (V l) (V r) * Real.exp (K * D₀ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (hV0 j) hVj 2
    _ = max (V l) (V r) ^ 2 * Real.exp (K * D₀ ^ 2) ^ 2 := by ring
    _ ≤ (V l ^ 2 + V r ^ 2) * Real.exp (K * D₀ ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hM (by positivity)
    _ = _ := by ring

end NlsGge.InfiniteVolume.PositiveEnergy
