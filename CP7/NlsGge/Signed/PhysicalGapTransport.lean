import Mathlib

/-! R44 (FP-03 rev5): exact change of variables `x = Lλ` between the unit-gap gap-integral terms and the
physical-variable gap-integral terms, with interval integrability, summability and the sum identity.
Generic in the gap endpoints `g⁻ g⁺ : ℤ → ℝ`, height `v`, symbol `S`; no hypothesis beyond `0 < L`
(plus the unit-variable integrability/summability that is being transported). -/
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace NlsGge.Signed.Periodic

/-- Physical-variable term. -/
def physGapTerm (S : ℝ → ℝ) (L : ℝ) (gl gu : ℤ → ℝ) (v : ℝ → ℝ) (n : ℤ) : ℝ :=
  (2 * L / Real.pi) * ∫ lam in (gl n / L)..(gu n / L),
    (S (2 * lam) - S (2 * Real.pi * n / L)) * (L⁻¹ * v (L * lam))

/-- Unit-variable term. -/
def unitGapTerm (S : ℝ → ℝ) (L : ℝ) (gl gu : ℤ → ℝ) (v : ℝ → ℝ) (n : ℤ) : ℝ :=
  (2 / (Real.pi * L)) * ∫ x in (gl n)..(gu n), (S (2 * x / L) - S (2 * Real.pi * n / L)) * v x

theorem physGapTerm_eq (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (gl gu : ℤ → ℝ) (v : ℝ → ℝ) (n : ℤ) :
    physGapTerm S L gl gu v n = unitGapTerm S L gl gu v n := by
  unfold physGapTerm unitGapTerm
  have hc : (fun lam : ℝ => (S (2 * lam) - S (2 * Real.pi * n / L)) * (L⁻¹ * v (L * lam))) =
      fun lam => L⁻¹ * ((fun x : ℝ => (S (2 * (x / L)) - S (2 * Real.pi * n / L)) * v x) (L * lam)) := by
    funext lam
    have : L * lam / L = lam := by field_simp
    simp only [this]; ring
  rw [hc, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
    (fun x : ℝ => (S (2 * (x / L)) - S (2 * Real.pi * n / L)) * v x) hL.ne']
  have e1 : L * (gl n / L) = gl n := by field_simp
  have e2 : L * (gu n / L) = gu n := by field_simp
  rw [e1, e2]
  have hf : (fun x : ℝ => (S (2 * (x / L)) - S (2 * Real.pi * n / L)) * v x) =
      fun x => (S (2 * x / L) - S (2 * Real.pi * n / L)) * v x := by
    funext x; simp only [mul_div_assoc]
  rw [hf, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

theorem physGap_intervalIntegrable (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (gl gu : ℤ → ℝ) (v : ℝ → ℝ) (n : ℤ)
    (h : IntervalIntegrable (fun x : ℝ => (S (2 * x / L) - S (2 * Real.pi * n / L)) * v x) volume (gl n) (gu n)) :
    IntervalIntegrable (fun lam : ℝ => (S (2 * lam) - S (2 * Real.pi * n / L)) * (L⁻¹ * v (L * lam)))
      volume (gl n / L) (gu n / L) := by
  have h1 : IntervalIntegrable (fun x : ℝ => (S (2 * (x / L)) - S (2 * Real.pi * n / L)) * v x) volume
      (gl n) (gu n) := by
    simpa only [mul_div_assoc] using h
  have h2 := h1.comp_mul_left (c := L) enorm_ne_top enorm_ne_top
  have hfun : (fun lam : ℝ => (S (2 * lam) - S (2 * Real.pi * n / L)) * (L⁻¹ * v (L * lam))) =
      fun lam => L⁻¹ * ((fun x : ℝ => (S (2 * (x / L)) - S (2 * Real.pi * n / L)) * v x) (L * lam)) := by
    funext lam
    have : L * lam / L = lam := by field_simp
    simp only [this]; ring
  rw [hfun]
  exact h2.const_mul L⁻¹

/-- Bundle: from the unit-variable facts, all physical-variable facts (integrability, absolute summability,
term identity, sum identity). -/
theorem physGap_bridge (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (gl gu : ℤ → ℝ) (v : ℝ → ℝ)
    (hi : ∀ n : ℤ, IntervalIntegrable (fun x : ℝ => (S (2 * x / L) - S (2 * Real.pi * n / L)) * v x)
      volume (gl n) (gu n))
    (hs : Summable (fun n : ℤ => |unitGapTerm S L gl gu v n|)) :
    (∀ n : ℤ, IntervalIntegrable (fun lam : ℝ => (S (2 * lam) - S (2 * Real.pi * n / L)) * (L⁻¹ * v (L * lam)))
      volume (gl n / L) (gu n / L)) ∧
    Summable (fun n : ℤ => |physGapTerm S L gl gu v n|) ∧
    (∀ n : ℤ, physGapTerm S L gl gu v n = unitGapTerm S L gl gu v n) ∧
    ∑' n : ℤ, physGapTerm S L gl gu v n = ∑' n : ℤ, unitGapTerm S L gl gu v n := by
  have he := physGapTerm_eq S L hL gl gu v
  refine ⟨fun n => physGap_intervalIntegrable S L hL gl gu v n (hi n), ?_, he, tsum_congr he⟩
  simpa only [he] using hs

end NlsGge.Signed.Periodic
