import Mathlib

/-!
# FP-16 helper, steps (G1)-(G3): convolution algebra, product split, r-fold induction

Generic measure theory on `ℝ` (no DEF-GAUSSIAN objects).

* `conv_mono_left`, `conv_mono_right`: monotonicity of `Measure.conv` in each argument.
* `conv_smul_right`, `smul_measure_mono`: scalar linearity and monotonicity.
* `conv_dirac_zero`: `μ ∗ δ_0 = μ`.
* `pi_map_sum_succ`: `(pi_{r+1} μ).map (∑) = μ ∗ (pi_r μ).map (∑)`.
* `pi_map_sum_bound`: if `μ_N ≤ β` and `β ∗ β ≤ K • β`, then `(pi_{r+1} μ_N).map (∑) ≤ K^r • β`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace NlsGge.Signed.CovarianceAux

theorem conv_mono_left {μ μ' ν : Measure ℝ} [SFinite ν] (h : μ ≤ μ') : μ ∗ ν ≤ μ' ∗ ν := by
  have hadd : Measurable (fun x : ℝ × ℝ => x.1 + x.2) := measurable_fst.add measurable_snd
  refine Measure.le_iff.2 fun B hB => ?_
  have hS := hadd hB
  rw [Measure.conv, Measure.conv, Measure.map_apply hadd hB, Measure.map_apply hadd hB,
    Measure.prod_apply hS, Measure.prod_apply hS]
  exact lintegral_mono' h le_rfl

theorem conv_mono_right {μ ν ν' : Measure ℝ} [SFinite μ] [SFinite ν] [SFinite ν'] (h : ν ≤ ν') :
    μ ∗ ν ≤ μ ∗ ν' := by
  have hadd : Measurable (fun x : ℝ × ℝ => x.1 + x.2) := measurable_fst.add measurable_snd
  refine Measure.le_iff.2 fun B hB => ?_
  have hS := hadd hB
  rw [Measure.conv, Measure.conv, Measure.map_apply hadd hB, Measure.map_apply hadd hB,
    Measure.prod_apply_symm hS, Measure.prod_apply_symm hS]
  exact lintegral_mono' h le_rfl

theorem conv_smul_right (μ ν : Measure ℝ) (c : ℝ≥0∞) [SFinite μ] [SFinite ν] :
    μ ∗ (c • ν) = c • (μ ∗ ν) := by
  rw [Measure.conv, Measure.conv, Measure.prod_smul_right, Measure.map_smul]
  all_goals (try fun_prop)

theorem smul_measure_mono (c : ℝ≥0∞) {μ ν : Measure ℝ} (h : μ ≤ ν) : c • μ ≤ c • ν :=
  Measure.le_iff.2 fun s hs => by
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Measure.le_iff.1 h s hs) zero_le

theorem conv_dirac_zero (μ : Measure ℝ) [SFinite μ] : μ ∗ Measure.dirac 0 = μ := by
  rw [Measure.conv_dirac]
  simp

/-- Splitting off the first coordinate of a product measure under the sum. -/
theorem pi_map_sum_succ (μ : Measure ℝ) [SigmaFinite μ] (r : ℕ) :
    (Measure.pi fun _ : Fin (r + 1) => μ).map (fun x : Fin (r + 1) → ℝ => ∑ i, x i) =
      μ ∗ (Measure.pi fun _ : Fin r => μ).map (fun x : Fin r → ℝ => ∑ i, x i) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => μ) 0
  have hsum : Measurable (fun x : Fin r → ℝ => ∑ i, x i) := by fun_prop
  have hg : Measurable (fun z : ℝ × (Fin r → ℝ) => z.1 + ∑ j, z.2 j) := by fun_prop
  have he : Measurable (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).measurable
  have hfe : (fun x : Fin (r + 1) → ℝ => ∑ i, x i) =
      (fun z : ℝ × (Fin r → ℝ) => z.1 + ∑ j, z.2 j) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0) := by
    funext x
    simp [MeasurableEquiv.piFinSuccAbove, Fin.sum_univ_succ, Fin.tail]
  have hpm : μ.prod ((Measure.pi fun _ : Fin r => μ).map (fun x : Fin r → ℝ => ∑ i, x i)) =
      (μ.prod (Measure.pi fun _ : Fin r => μ)).map
        (Prod.map id (fun x : Fin r → ℝ => ∑ i, x i)) := by
    rw [← Measure.map_prod_map μ _ measurable_id hsum, Measure.map_id]
  have hadd : Measurable (fun x : ℝ × ℝ => x.1 + x.2) := measurable_fst.add measurable_snd
  rw [hfe, ← Measure.map_map hg he, hmp.map_eq, Measure.conv, hpm,
    Measure.map_map hadd (measurable_id.prodMap hsum)]
  congr 1

/-- Base-free induction: `(pi_{r+1} μ_N).map (∑) ≤ K^r β` from `μ_N ≤ β` and `β ∗ β ≤ K β`. -/
theorem pi_map_sum_bound {μN β : Measure ℝ} [IsFiniteMeasure μN] [SFinite β] {K : ℝ≥0∞}
    (hμ : μN ≤ β) (hK : β ∗ β ≤ K • β) (r : ℕ) :
    (Measure.pi fun _ : Fin (r + 1) => μN).map (fun x : Fin (r + 1) → ℝ => ∑ i, x i) ≤
      K ^ r • β := by
  induction r with
  | zero =>
    have h0 : (Measure.pi fun _ : Fin 0 => μN).map (fun x : Fin 0 → ℝ => ∑ i, x i) =
        Measure.dirac 0 := by
      rw [Measure.pi_of_empty (fun _ : Fin 0 => μN) (fun i => i.elim0), Measure.map_dirac]
      simp
    rw [pi_map_sum_succ μN 0, h0, conv_dirac_zero, pow_zero, one_smul]
    exact hμ
  | succ r ih =>
    rw [pi_map_sum_succ μN (r + 1)]
    calc μN ∗ ((Measure.pi fun _ : Fin (r + 1) => μN).map (fun x : Fin (r + 1) → ℝ => ∑ i, x i))
        ≤ β ∗ ((Measure.pi fun _ : Fin (r + 1) => μN).map (fun x : Fin (r + 1) → ℝ => ∑ i, x i)) :=
          conv_mono_left hμ
      _ ≤ β ∗ (K ^ r • β) := conv_mono_right ih
      _ = K ^ r • (β ∗ β) := by rw [conv_smul_right]
      _ ≤ K ^ r • (K • β) := smul_measure_mono _ hK
      _ = K ^ (r + 1) • β := by rw [smul_smul, ← pow_succ]

end NlsGge.Signed.CovarianceAux

end
