import NlsGge.Signed.FourierPartitionBoundSchurSymbol
import NlsGge.Signed.SymbolEstimates

/-! CP7 FP-13 item (5a): logarithmic derivative of a convex reference and the local lower bound
`S(2l) ≥ exp(-K |l - πm| |m|^{ρ-1}) S(2πm)` for `|l - πm| ≤ 1`, `ρ = 2/p` (source: "the logarithmic symbol derivative
and the gap/action estimates", proof of FP-13). -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace NlsGge.Signed.Periodic
open NlsGge.Signed

theorem symbol_deriv_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {s : ℕ → ℝ} (hs : IsConvexReference p b s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ,
      |deriv (evenSeries s) r| ≤ K * evenSeries s r * (max 1 |r|) ^ (2 / p - 1) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨B, η, hW⟩ := hs
  have hB : 0 < B := hW.1
  have hη : 0 < η := hW.2.1
  have hbd : ∀ j, |s j| ≤ B * factorialWeight p b j := hW.2.2.1
  obtain ⟨C, hC1, hC⟩ := derivative_estimate_core hp hb hB hη
  refine ⟨C ^ 2, by positivity, fun r => ?_⟩
  have hsum := summable_abs_mul_pow_of_bound hp0 s hbd
  have ha : ∀ j, 0 ≤ (fun j => |s j|) j ∧ (fun j => |s j|) j ≤ B * factorialWeight p b j :=
    fun j => ⟨abs_nonneg _, hbd j⟩
  have h1 := ((hC (fun j => |s j|) (evenSeries s) ha (fun r => hW.le_evenSeries hp0 r)).2 1 le_rfl |r|
    (abs_nonneg r)).2
  have hSabs : evenSeries s |r| = evenSeries s r := by
    rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, evenSeries_even]
  have hsumA : ∀ ρ : ℝ, Summable (fun j => |(fun j => |s j|) j| * |ρ| ^ (2 * j)) := by
    intro ρ; simpa using hsum ρ
  rw [iteratedDeriv_evenSeries (fun j => |s j|) hsumA 1] at h1
  have hder : deriv (evenSeries s) r = evenSeriesDeriv s 1 r := by
    rw [← iteratedDeriv_one, iteratedDeriv_evenSeries s hsum 1]
  have hle : |evenSeriesDeriv s 1 r| ≤ evenSeriesDeriv (fun j => |s j|) 1 |r| := by
    unfold evenSeriesDeriv
    have hsm := summable_term s hsum 1 r
    have hsmA := summable_term (fun j => |s j|) hsumA 1 |r|
    calc |∑' j : ℕ, s j * (((2 * j).descFactorial 1 : ℕ) : ℝ) * r ^ (2 * j - 1)|
        = ‖∑' j : ℕ, s j * (((2 * j).descFactorial 1 : ℕ) : ℝ) * r ^ (2 * j - 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j : ℕ, ‖s j * (((2 * j).descFactorial 1 : ℕ) : ℝ) * r ^ (2 * j - 1)‖ := norm_tsum_le_tsum_norm hsm.norm
      _ = ∑' j : ℕ, |s j| * (((2 * j).descFactorial 1 : ℕ) : ℝ) * |r| ^ (2 * j - 1) := by
          refine tsum_congr fun j => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  have hmax : max (max 1 |r|) (((1 : ℕ) : ℝ) ^ (p / 2)) = max 1 |r| := by
    simp
  have hexp : -(((1 : ℕ) : ℝ) * (1 - 2 / p)) = 2 / p - 1 := by simp
  rw [hmax, hexp, hSabs] at h1
  rw [hder]
  calc |evenSeriesDeriv s 1 r| ≤ evenSeriesDeriv (fun j => |s j|) 1 |r| := hle
    _ ≤ C ^ (1 + 1) * evenSeries s r * (max 1 |r|) ^ (2 / p - 1) := h1
    _ = C ^ 2 * evenSeries s r * (max 1 |r|) ^ (2 / p - 1) := by norm_num

theorem symbol_local_lower {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {s : ℕ → ℝ} (hs : IsConvexReference p b s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℤ) (l : ℝ), 1 ≤ |(m : ℝ)| → |l - Real.pi * m| ≤ 1 →
      Real.exp (-(K * |l - Real.pi * m| * |(m : ℝ)| ^ (2 / p - 1))) * evenSeries s (2 * Real.pi * m) ≤
        evenSeries s (2 * l) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K0, hK0, hK⟩ := symbol_deriv_bound hp hb hs
  have hpos : ∀ r, 0 < evenSeries s r := IsConvexReference.evenSeries_pos hp0 hs
  obtain ⟨B, η, hW⟩ := id hs
  have hsum := summable_abs_mul_pow_of_bound hp0 s hW.2.2.1
  have hSd : ContDiff ℝ ∞ (evenSeries s) := contDiff_evenSeries s hsum
  have hdiffS : Differentiable ℝ (evenSeries s) := hSd.differentiable (by simp)
  refine ⟨2 * K0, by positivity, fun m l hm hl => ?_⟩
  set g : ℝ → ℝ := fun x => Real.log (evenSeries s x) with hg
  have hgd : ∀ x, DifferentiableAt ℝ g x := fun x =>
    (hdiffS x).log (hpos x).ne'
  have hgder : ∀ x, deriv g x = deriv (evenSeries s) x / evenSeries s x := fun x => by
    simp only [hg]; rw [deriv.log (hdiffS x) (hpos x).ne']
  have hexpo : 2 / p - 1 ≤ 0 := by
    have : 2 / p ≤ 1 := by rw [div_le_one hp0]; linarith
    linarith
  have hseg : ∀ x ∈ Set.uIcc (2 * Real.pi * m) (2 * l), |(m : ℝ)| ≤ |x| := by
    intro x hx
    have h1 : |x - 2 * Real.pi * m| ≤ |2 * l - 2 * Real.pi * m| := Set.abs_sub_left_of_mem_uIcc hx
    have h2 : |2 * l - 2 * Real.pi * m| ≤ 2 := by
      have : 2 * l - 2 * Real.pi * m = 2 * (l - Real.pi * m) := by ring
      rw [this, abs_mul]; norm_num; linarith
    have h3 : |2 * Real.pi * (m : ℝ)| = 2 * Real.pi * |(m : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]; norm_num
    have h4 : |2 * Real.pi * (m : ℝ)| ≤ |x| + |x - 2 * Real.pi * m| := by
      calc |2 * Real.pi * (m : ℝ)| = |x - (x - 2 * Real.pi * m)| := by ring_nf
        _ ≤ |x| + |x - 2 * Real.pi * m| := abs_sub _ _
    have := Real.pi_gt_three
    nlinarith
  have hbound : ∀ x ∈ Set.uIcc (2 * Real.pi * m) (2 * l),
      ‖deriv g x‖ ≤ K0 * |(m : ℝ)| ^ (2 / p - 1) := by
    intro x hx
    have hxm := hseg x hx
    rw [hgder, Real.norm_eq_abs, abs_div, abs_of_pos (hpos x), div_le_iff₀ (hpos x)]
    refine (hK x).trans ?_
    have hmax : |(m : ℝ)| ≤ max 1 |x| := hxm.trans (le_max_right _ _)
    have hr : (max 1 |x|) ^ (2 / p - 1) ≤ |(m : ℝ)| ^ (2 / p - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hmax hexpo
    calc K0 * evenSeries s x * (max 1 |x|) ^ (2 / p - 1)
        ≤ K0 * evenSeries s x * |(m : ℝ)| ^ (2 / p - 1) :=
          mul_le_mul_of_nonneg_left hr (mul_nonneg hK0 (hpos x).le)
      _ = K0 * |(m : ℝ)| ^ (2 / p - 1) * evenSeries s x := by ring
  have hmvt := (convex_uIcc (2 * Real.pi * m) (2 * l)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hgd x) hbound Set.left_mem_uIcc Set.right_mem_uIcc
  have hdiff : g (2 * Real.pi * m) - g (2 * l) ≤ K0 * |(m : ℝ)| ^ (2 / p - 1) * |2 * l - 2 * Real.pi * m| := by
    have := hmvt
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    calc g (2 * Real.pi * m) - g (2 * l) ≤ |g (2 * l) - g (2 * Real.pi * m)| := by
          rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ _ := this
  have habs : |2 * l - 2 * Real.pi * m| = 2 * |l - Real.pi * m| := by
    have : 2 * l - 2 * Real.pi * m = 2 * (l - Real.pi * m) := by ring
    rw [this, abs_mul]; norm_num
  rw [habs] at hdiff
  have key : g (2 * Real.pi * m) - 2 * K0 * |l - Real.pi * m| * |(m : ℝ)| ^ (2 / p - 1) ≤ g (2 * l) := by
    nlinarith
  have := Real.exp_le_exp.mpr key
  rw [Real.exp_sub, Real.exp_log (hpos _)] at this
  calc Real.exp (-(2 * K0 * |l - Real.pi * m| * |(m : ℝ)| ^ (2 / p - 1))) * evenSeries s (2 * Real.pi * m)
      = evenSeries s (2 * Real.pi * m) / Real.exp (2 * K0 * |l - Real.pi * m| * |(m : ℝ)| ^ (2 / p - 1)) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ evenSeries s (2 * l) := by
        convert this using 2
        simp only [hg]
        rw [Real.exp_log (hpos _)]


end NlsGge.Signed.Periodic
