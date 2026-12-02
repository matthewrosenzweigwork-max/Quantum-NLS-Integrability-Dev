import LiebLiniger.FixedPeriod.Conditional.Nls004G01
import NlsGge.Schur.ActualSchurGapEnergyLower38V1

/-! NLS-004 G08 P1: the source log-slope and gap comparison at scale `b`.
Support only; constants precede the bounded base sequence. -/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge NlsGge.Weights NlsGge.Pilot NlsGge.Schur

private lemma gap_scale_half (b r K : ℝ) (hb : 0 < b) (hr : 0 < r) :
    b * (K * (b * r) ^ (-1 / 2 : ℝ)) = K * Real.sqrt b * r ^ (-1 / 2 : ℝ) := by
  have h : b * b ^ (-1 / 2 : ℝ) = Real.sqrt b := by
    calc
      b * b ^ (-1 / 2 : ℝ) = b ^ (1 : ℝ) * b ^ (-1 / 2 : ℝ) := by
        rw [Real.rpow_one]
      _ = b ^ ((1 : ℝ) + (-1 / 2)) := (Real.rpow_add hb _ _).symm
      _ = Real.sqrt b := by rw [Real.sqrt_eq_rpow]; norm_num
  rw [Real.mul_rpow hb.le hr.le]
  calc
    b * (K * (b ^ (-1 / 2 : ℝ) * r ^ (-1 / 2 : ℝ))) =
      K * (b * b ^ (-1 / 2 : ℝ)) * r ^ (-1 / 2 : ℝ) := by ring
    _ = _ := by rw [h]

private theorem V_log_slope (b lo up : ℝ) (hb : 0 < b)
    (hlo : 0 < lo) (hlu : lo ≤ up) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : BoundedCoefficients lo up,
      ∀ m x y : ℝ, 0 < m → m ≤ x → x ≤ y →
        V b d.val x ≤ V b d.val y ∧
        V b d.val y ≤ V b d.val x * Real.exp (C * m ^ (-1 / 2 : ℝ) * (y - x)) := by
  obtain ⟨C, hC, hs⟩ := weight_log_slope38 lo up hlo hlu
  refine ⟨C * Real.sqrt b, mul_pos hC (Real.sqrt_pos.2 hb), ?_⟩
  intro d m x y hm hmx hxy
  obtain ⟨hmono, hbound⟩ := hs d.val (fun j => (d.property.2.2 j).1)
    (fun j => (d.property.2.2 j).2) (b * m) (b * x) (b * y)
    (mul_pos hb hm) (mul_le_mul_of_nonneg_left hmx hb.le)
    (mul_le_mul_of_nonneg_left hxy hb.le)
  refine ⟨hmono, ?_⟩
  have heq : C * (b * m) ^ (-1 / 2 : ℝ) * (b * y - b * x) =
      (C * Real.sqrt b) * m ^ (-1 / 2 : ℝ) * (y - x) := by
    calc
      _ = (b * (C * (b * m) ^ (-1 / 2 : ℝ))) * (y - x) := by ring
      _ = _ := by rw [gap_scale_half b m C hb hm]
  rw [heq] at hbound
  exact hbound

/-- Uniform geometric-symbol comparison on a localized nonzero gap. -/
theorem V_gap_lower (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : BoundedCoefficients lo up,
      ∀ (n : ℤ) (lam δ : ℝ), n ≠ 0 → |lam + n * Real.pi| ≤ δ → 2 * δ ≤ Real.pi * |(n : ℝ)| →
        V b d.val (2 * Real.pi * n) *
            Real.exp (-(C * (Real.pi * |(n : ℝ)|) ^ (-1 / 2 : ℝ) * (2 * δ))) ≤
          V b d.val (2 * lam) := by
  obtain ⟨C, hCpos, hC⟩ := V_log_slope b lo up hb hlo hlu
  refine ⟨C, hCpos, ?_⟩
  intro d n lam δ hn hlam hδ
  have hnpos : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hpn : 0 < Real.pi * |(n : ℝ)| := by positivity
  set m := Real.pi * |(n : ℝ)| with hm
  set s := |2 * lam| with hs
  set t := 2 * Real.pi * |(n : ℝ)| with ht
  have hWs : V b d.val (2 * lam) = V b d.val s := by
    rcases abs_cases (2 * lam) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hs, h]
    · rw [hs, h, ← V_even]
  have hWt : V b d.val (2 * Real.pi * n) = V b d.val t := by
    rcases abs_cases (n : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [ht, h]
    · rw [ht, h, show 2 * Real.pi * -(n : ℝ) = -(2 * Real.pi * n) by ring,
        ← V_even]
  have hdist : |s - t| ≤ 2 * δ := by
    have h1 : |s - t| ≤ |2 * lam - (-(2 * Real.pi * n))| := by
      have : t = |-(2 * Real.pi * n)| := by
        rw [ht, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      rw [hs, this]; exact abs_abs_sub_abs_le_abs_sub _ _
    have h2 : 2 * lam - (-(2 * Real.pi * n)) = 2 * (lam + n * Real.pi) := by ring
    rw [h2, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h1
    linarith
  have hsm : m ≤ s := by
    have := (abs_le.mp hdist).1
    have : t - 2 * δ ≤ s := by linarith
    rw [hm]; nlinarith [ht]
  have htm : m ≤ t := by rw [hm, ht]; nlinarith
  rw [hWs, hWt]
  rcases le_total s t with hst | hts
  · obtain ⟨-, h2⟩ := hC d m s t hpn hsm hst
    have hexp : Real.exp (C * m ^ (-1 / 2 : ℝ) * (t - s)) ≤
        Real.exp (C * m ^ (-1 / 2 : ℝ) * (2 * δ)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := (abs_le.mp hdist).2
      have := le_abs_self (t - s)
      rw [abs_sub_comm] at hdist; linarith [abs_sub_comm s t]
    have hWspos := V_pos lo up b hlo hlu d s
    have hpos := Real.exp_pos (C * m ^ (-1 / 2 : ℝ) * (2 * δ))
    rw [Real.exp_neg]
    rw [mul_inv_le_iff₀ hpos]
    calc V b d.val t ≤ V b d.val s * Real.exp (C * m ^ (-1 / 2 : ℝ) * (t - s)) := h2
      _ ≤ V b d.val s * Real.exp (C * m ^ (-1 / 2 : ℝ) * (2 * δ)) :=
          mul_le_mul_of_nonneg_left hexp hWspos.le
  · obtain ⟨h1, -⟩ := hC d m t s hpn htm hts
    have hWtpos := V_pos lo up b hlo hlu d t
    have : Real.exp (-(C * m ^ (-1 / 2 : ℝ) * (2 * δ))) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ δ := by nlinarith [abs_nonneg (lam + n * Real.pi)]
      have : 0 ≤ C * m ^ (-1 / 2 : ℝ) * (2 * δ) := by positivity
      linarith
    calc V b d.val t * Real.exp (-(C * m ^ (-1 / 2 : ℝ) * (2 * δ)))
        ≤ V b d.val t * 1 := mul_le_mul_of_nonneg_left this hWtpos.le
      _ ≤ _ := by rw [mul_one]; exact h1

end LiebLiniger.FixedPeriod.Conditional.Nls004
