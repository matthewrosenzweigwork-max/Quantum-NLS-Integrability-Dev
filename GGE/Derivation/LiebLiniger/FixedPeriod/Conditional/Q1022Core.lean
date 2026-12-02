/-
`LLFP-Q1-022` (general, contract-free core): "Exponentiate the logarithmic products".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` (SHA-256
`25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561`) l.967-978 (label `fld:eq:taueigen`; proof of
`fld:lem:transferlimit`): "Substitution in `fld:eq:taueigen` gives the limit `2 cos(L zeta/2 - C_E(zeta))`".

Purely analytic statement, for an ARBITRARY family of real root vectors `k e : Fin (N e) -> R` (no Bethe equation used):
if `e * N e <= M` for small `e > 0` and the empirical Cauchy sums `sum_a e/(zeta - k_a)` converge uniformly on a compact `K`
with `|Im zeta| >= eta > 0` (as `e -> 0+`) to some `C`, then the source eigenvalue
`t(zeta) = exp(-i zeta L/2) prod_a (1 + i e/(zeta - k_a)) + exp(i zeta L/2) prod_a (1 - i e/(zeta - k_a))`
(`LLFPTransferEigenvalue`) converges uniformly on `K` to `2 cos(L zeta/2 - C zeta)`.

Route (source/packet skeleton): Q1-019 (`TransferProductLog`: power-series logarithm sums `S_pm`, `exp S_pm = prod`, remainder
`<= 2 eta^-2 e M`) gives `S_pm -> +- i C` uniformly on `K`; `|C| <= M/eta`; `exp` is Lipschitz on bounded sets
(`||exp a - exp b|| <= 2 exp(||b||) ||a - b||` for `||a - b|| <= 1`) so the exponentials of the full exponents converge; add; then
`exp(i u) + exp(-i u) = 2 cos u`.  No contract field, no provider hypothesis.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.TransferProductLog
import LiebLiniger.FixedPeriod.Conditional.ProviderContracts

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open Filter Set
open LiebLiniger.FixedPeriod.Quantum
open scoped Topology

section Uniform

/-- Closeness of a uniformly convergent comparison family transfers uniform convergence. -/
theorem tendstoUniformlyOn_of_dist_le {β : Type*} {S : Set β} {a c : ℝ → β → ℂ} {f : β → ℂ}
    {r : ℝ → ℝ} {l : Filter ℝ} (hc : TendstoUniformlyOn c f l S) (hr : Tendsto r l (𝓝 0))
    (hd : ∀ᶠ e in l, ∀ z ∈ S, dist (a e z) (c e z) ≤ r e) : TendstoUniformlyOn a f l S := by
  rw [Metric.tendstoUniformlyOn_iff] at hc ⊢
  intro δ hδ
  have h1 := hc (δ / 2) (by positivity)
  have h2 : ∀ᶠ e in l, r e < δ / 2 := hr.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [h1, h2, hd] with e he1 he2 he3 z hz
  have h3 := he3 z hz
  rw [dist_comm] at h3
  have h4 := he1 z hz
  calc dist (f z) (a e z) ≤ dist (f z) (c e z) + dist (c e z) (a e z) := dist_triangle _ _ _
    _ < δ := by linarith

/-- Sum of two uniformly convergent complex families. -/
theorem tendstoUniformlyOn_add' {β : Type*} {S : Set β} {a₁ a₂ : ℝ → β → ℂ} {f₁ f₂ : β → ℂ} {l : Filter ℝ}
    (h₁ : TendstoUniformlyOn a₁ f₁ l S) (h₂ : TendstoUniformlyOn a₂ f₂ l S) :
    TendstoUniformlyOn (fun e z => a₁ e z + a₂ e z) (fun z => f₁ z + f₂ z) l S := by
  rw [Metric.tendstoUniformlyOn_iff] at h₁ h₂ ⊢
  intro δ hδ
  filter_upwards [h₁ (δ / 2) (by positivity), h₂ (δ / 2) (by positivity)] with e he₁ he₂ z hz
  have h3 := he₁ z hz
  have h4 := he₂ z hz
  calc dist (f₁ z + f₂ z) (a₁ e z + a₂ e z) ≤ dist (f₁ z) (a₁ e z) + dist (f₂ z) (a₂ e z) :=
        dist_add_add_le _ _ _ _
    _ < δ := by linarith

/-- Adding a fixed function preserves uniform convergence. -/
theorem tendstoUniformlyOn_const_add {β : Type*} {S : Set β} {a : ℝ → β → ℂ} {f : β → ℂ} {l : Filter ℝ}
    (g : β → ℂ) (h : TendstoUniformlyOn a f l S) :
    TendstoUniformlyOn (fun e z => g z + a e z) (fun z => g z + f z) l S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro δ hδ
  filter_upwards [h δ hδ] with e he z hz
  rw [dist_add_left]
  exact he z hz

/-- Multiplying by a fixed unimodular constant preserves uniform convergence. -/
theorem tendstoUniformlyOn_unit_mul {β : Type*} {S : Set β} {a : ℝ → β → ℂ} {f : β → ℂ} {l : Filter ℝ}
    {s : ℂ} (hs : ‖s‖ = 1) (h : TendstoUniformlyOn a f l S) :
    TendstoUniformlyOn (fun e z => s * a e z) (fun z => s * f z) l S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro δ hδ
  filter_upwards [h δ hδ] with e he z hz
  rw [dist_eq_norm, ← mul_sub, norm_mul, hs, one_mul, ← dist_eq_norm]
  exact he z hz

/-- `exp` preserves uniform convergence when the limit is bounded (`exp` is Lipschitz near a bounded limit). -/
theorem tendstoUniformlyOn_cexp {β : Type*} {S : Set β} {a : ℝ → β → ℂ} {b : β → ℂ} {l : Filter ℝ} {B : ℝ}
    (hb : ∀ z ∈ S, ‖b z‖ ≤ B) (h : TendstoUniformlyOn a b l S) :
    TendstoUniformlyOn (fun e z => Complex.exp (a e z)) (fun z => Complex.exp (b z)) l S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro δ hδ
  set c : ℝ := 2 * Real.exp B + 1 with hc
  have hcpos : 0 < c := by positivity
  have h1 := h (min 1 (δ / c)) (lt_min one_pos (div_pos hδ hcpos))
  filter_upwards [h1] with e he z hz
  have hd := he z hz
  have hn : ‖a e z - b z‖ < min 1 (δ / c) := by
    rw [← dist_eq_norm, dist_comm]; exact hd
  have h1' : ‖a e z - b z‖ ≤ 1 := (hn.trans_le (min_le_left _ _)).le
  have hx : ‖a e z - b z‖ < δ / c := hn.trans_le (min_le_right _ _)
  have hxc : ‖a e z - b z‖ * c < δ := (lt_div_iff₀ hcpos).1 hx
  have key : Complex.exp (a e z) = Complex.exp (b z) * Complex.exp (a e z - b z) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp : ‖Complex.exp (b z)‖ ≤ Real.exp B := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hb z hz))
  have hsub : ‖Complex.exp (b z) - Complex.exp (a e z)‖ =
      ‖Complex.exp (b z)‖ * ‖Complex.exp (a e z - b z) - 1‖ := by
    rw [← norm_mul, ← norm_neg]
    congr 1
    rw [key]; ring
  calc dist (Complex.exp (b z)) (Complex.exp (a e z)) = ‖Complex.exp (b z) - Complex.exp (a e z)‖ :=
        dist_eq_norm _ _
    _ = ‖Complex.exp (b z)‖ * ‖Complex.exp (a e z - b z) - 1‖ := hsub
    _ ≤ Real.exp B * (2 * ‖a e z - b z‖) :=
        mul_le_mul hexp (Complex.norm_exp_sub_one_le h1') (norm_nonneg _) (Real.exp_pos B).le
    _ ≤ ‖a e z - b z‖ * c := by
        rw [hc]; nlinarith [norm_nonneg (a e z - b z)]
    _ < δ := hxc

end Uniform

section Core

/-- Norm of a single term `e/(zeta - k)` of the empirical Cauchy sum. -/
theorem norm_cauchyTerm_le {e η r : ℝ} {z : ℂ} (he : 0 < e) (hη : 0 < η) (hz : η ≤ |z.im|) :
    ‖(e : ℂ) / (z - (r : ℂ))‖ ≤ e / η := by
  have := norm_transferLogIncrement_le e η r z false he hη hz
  simpa only [transferLogIncrement, norm_mul, norm_transferLogSign, one_mul] using this

/-- `|sum_a e/(zeta - k_a)| <= e N / eta`. -/
theorem norm_transferCauchySum_le {N : ℕ} {e η : ℝ} (k : Fin N → ℝ) {z : ℂ} (he : 0 < e) (hη : 0 < η)
    (hz : η ≤ |z.im|) : ‖transferCauchySum e k z‖ ≤ e * (N : ℝ) / η := by
  calc ‖transferCauchySum e k z‖ ≤ ∑ a : Fin N, ‖(e : ℂ) / (z - (k a : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin N, e / η := Finset.sum_le_sum fun a _ => norm_cauchyTerm_le he hη hz
    _ = e * (N : ℝ) / η := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The source eigenvalue as a sum of exponentials of the local logarithm sums
(`exp(sum log(1 + w_a)) = prod (1 + w_a)`, Q1-019), for `0 < e < eta/2`, `eta <= |Im zeta|`. -/
theorem transferEigenvalue_eq_exp_add {N : ℕ} (L e η : ℝ) (k : Fin N → ℝ) (z : ℂ) (hη : 0 < η)
    (he : 0 < e) (hsmall : e < η / 2) (hz : η ≤ |z.im|) :
    LLFPTransferEigenvalue L e k z =
      Complex.exp (-(Complex.I * z * (L : ℂ) / 2) + transferLogSum e k z false) +
      Complex.exp (Complex.I * z * (L : ℂ) / 2 + transferLogSum e k z true) := by
  have hF := (transfer_log_powerSeries_and_exp_product e η k z false hη he hsmall hz).2
  have hT := (transfer_log_powerSeries_and_exp_product e η k z true hη he hsmall hz).2
  rw [Complex.exp_add, Complex.exp_add, hF, hT, LLFPTransferEigenvalue]
  congr 2
  · refine Finset.prod_congr rfl fun a _ => ?_
    simp only [transferLogIncrement, transferLogSign, Bool.false_eq_true, ite_false]
    ring
  · refine Finset.prod_congr rfl fun a _ => ?_
    simp only [transferLogIncrement, transferLogSign, ite_true]
    ring

/-- **`LLFP-Q1-022`, contract-free core.**  For an arbitrary real root family `k e : Fin (N e) -> R` with
`e N(e) <= M` eventually as `e -> 0+`: if the empirical Cauchy sums `sum_a e/(zeta - k_a)` converge uniformly to `C` on a compact `K`
with `|Im zeta| >= eta > 0` on `K`, then the transfer eigenvalue converges uniformly on `K` to `2 cos(L zeta/2 - C zeta)`. -/
theorem transferEigenvalue_tendstoUniformlyOn_core (L M η : ℝ) (hη : 0 < η) {N : ℝ → ℕ}
    (k : ∀ e : ℝ, Fin (N e) → ℝ) {K : Set ℂ} (hK : IsCompact K) (hKη : ∀ z ∈ K, η ≤ |z.im|)
    (hmass : ∀ᶠ e in 𝓝[>] (0 : ℝ), e * (N e : ℝ) ≤ M) {C : ℂ → ℂ}
    (hC : TendstoUniformlyOn (fun e z => transferCauchySum e (k e) z) C (𝓝[>] (0 : ℝ)) K) :
    TendstoUniformlyOn (fun e z => LLFPTransferEigenvalue L e (k e) z)
      (fun z => 2 * Complex.cos ((L : ℂ) * z / 2 - C z)) (𝓝[>] (0 : ℝ)) K := by
  have hpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  have hsm : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < η / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  have hM0 : 0 ≤ M := by
    obtain ⟨e, h1, h2⟩ := (hmass.and hpos).exists
    exact le_trans (mul_nonneg h2.le (Nat.cast_nonneg _)) h1
  -- bound on the limit `C`
  have hCb : ∀ z ∈ K, ‖C z‖ ≤ M / η := by
    intro z hz
    refine le_of_tendsto (hC.tendsto_at hz).norm ?_
    filter_upwards [hmass, hpos] with e h1 h2
    exact (norm_transferCauchySum_le (k e) h2 hη (hKη z hz)).trans
      (div_le_div_of_nonneg_right h1 hη.le)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  -- convergence of the two logarithm sums
  have hlog : ∀ negative : Bool, TendstoUniformlyOn
      (fun e z => transferLogSum e (k e) z negative) (fun z => transferLogSign negative * C z)
      (𝓝[>] (0 : ℝ)) K := by
    intro negative
    have hc := tendstoUniformlyOn_unit_mul (norm_transferLogSign negative) hC
    have hr : Tendsto (fun e : ℝ => 2 / η ^ 2 * e * M) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun e : ℝ => 2 / η ^ 2 * e * M) (𝓝 0) (𝓝 (2 / η ^ 2 * 0 * M)) :=
        ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
      rw [mul_zero, zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine tendstoUniformlyOn_of_dist_le hc hr ?_
    filter_upwards [hmass, hpos, hsm] with e h1 h2 h3 z hz
    rw [dist_eq_norm]
    have hrem := transfer_log_remainder e η M (k e) z negative hη h2 h3 (hKη z hz) h1
    exact hrem.1.trans hrem.2
  -- exponents
  have hI : ∀ z : ℂ, ‖Complex.I * z * (L : ℂ) / 2‖ = ‖z‖ * |L| / 2 := by
    intro z
    simp
  have hb₁ : ∀ z ∈ K, ‖-(Complex.I * z * (L : ℂ) / 2) + transferLogSign false * C z‖ ≤ R * |L| / 2 + M / η := by
    intro z hz
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg, hI]
      gcongr
      exact hR z hz
    · rw [norm_mul, norm_transferLogSign, one_mul]; exact hCb z hz
  have hb₂ : ∀ z ∈ K, ‖Complex.I * z * (L : ℂ) / 2 + transferLogSign true * C z‖ ≤ R * |L| / 2 + M / η := by
    intro z hz
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [hI]
      gcongr
      exact hR z hz
    · rw [norm_mul, norm_transferLogSign, one_mul]; exact hCb z hz
  have h₁ := tendstoUniformlyOn_cexp hb₁
    (tendstoUniformlyOn_const_add (fun z : ℂ => -(Complex.I * z * (L : ℂ) / 2)) (hlog false))
  have h₂ := tendstoUniformlyOn_cexp hb₂
    (tendstoUniformlyOn_const_add (fun z : ℂ => Complex.I * z * (L : ℂ) / 2) (hlog true))
  have h₃ := tendstoUniformlyOn_add' h₁ h₂
  have hlim : (fun z : ℂ => Complex.exp (-(Complex.I * z * (L : ℂ) / 2) + transferLogSign false * C z) +
      Complex.exp (Complex.I * z * (L : ℂ) / 2 + transferLogSign true * C z)) =
      fun z => 2 * Complex.cos ((L : ℂ) * z / 2 - C z) := by
    funext z
    have h2cos : 2 * Complex.cos ((L : ℂ) * z / 2 - C z) =
        Complex.exp (((L : ℂ) * z / 2 - C z) * Complex.I) +
          Complex.exp (-((L : ℂ) * z / 2 - C z) * Complex.I) := by
      rw [Complex.cos]; ring
    rw [h2cos, transferLogSign, transferLogSign]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [add_comm]
    congr 2 <;> ring
  rw [hlim] at h₃
  refine h₃.congr ?_
  filter_upwards [hpos, hsm] with e h2 h3 z hz
  exact (transferEigenvalue_eq_exp_add L e η (k e) z hη h2 h3 (hKη z hz)).symm

end Core

end LiebLiniger.FixedPeriod.Conditional
