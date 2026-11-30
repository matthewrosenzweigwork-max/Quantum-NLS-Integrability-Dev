import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.Windows
import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Signed.SymbolDefinitions
import NlsGge.Signed.StrongIndices
import NlsGge.Signed.FinitePerturbation
import NlsGge.InfiniteVolume.Fields.SmoothMetric
import NlsGge.InfiniteVolume.PositiveEnergy.MeasurableDensity
import NlsGge.Lane.CellEnergyBounds
import NlsGge.Lane.CellEnergyComparison

/-!
# MO-07: equivalence of the expected unit-cell energy conditions (`thm:MO-07`)

Export `NlsGge.InfiniteVolume.PositiveEnergy.expected_cell_energy_class_equivalence`

(probe SHA-256 `36ca898e...`): laws are probability measures on the admitted smooth-field carrier
`SmoothLocal`.  Conjunct 1 (generic comparison) is `forward_class` (certified MO-08 through
`strongWindows_comparison`, Tonelli, geometric cell profile) and `reverse_class` (pointwise `c_j ≤ B_c`).
Conjunct 2 (finite absolute-coefficient tails of admissible physical symbols) uses the certified
`admissible_finite_perturbation` (part 1) for the admissibility equivalence and
`strong_coefficients_in_sqrt_windows` (J = 0) for the windows, then the same two lemmas.  No `sorry`.
-/
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy

theorem expected_cell_energy_class_equivalence {p a b lam D δ₀ δ ε : ℝ} (hp : 2 ≤ p) (hb : 0 < b)
    (ha : 0 ≤ a) (hlam : 0 < lam) (hpar : StrongWindowParams D δ₀ δ ε) (j₀ : ℕ) (Bc : ℝ≥0) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ c : ℕ → ℝ≥0, (∀ j, c j ≤ Bc) → StrongWindows c D δ₀ δ ε j₀ →
        ∀ μ : Measure SmoothLocal, IsProbabilityMeasure μ →
          (∀ M : ℝ≥0∞,
            (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
              ∑' j : ℕ, (c j : ℝ≥0∞) * weight p a b j *
                ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ M →
            (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
              ∑' j : ℕ, weight p a b j *
                ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ C * (1 + M)) ∧
          (∀ M : ℝ≥0∞,
            (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
              ∑' j : ℕ, weight p a b j *
                ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ M →
            (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
              ∑' j : ℕ, (c j : ℝ≥0∞) * weight p a b j *
                ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ (Bc : ℝ≥0∞) * M)) ∧
    (2 < p → ∀ β β' : ℕ → ℝ, ∀ N : ℕ, (∀ j, N ≤ j → β' j = β j) →
      (NlsGge.Signed.IsAdmissible p b β ↔ NlsGge.Signed.IsAdmissible p b β') ∧
      (NlsGge.Signed.IsAdmissible p b β →
        ∃ Bc' : ℝ≥0, (∀ j, Real.toNNReal (|β' j| / NlsGge.Signed.factorialWeight p b j) ≤ Bc') ∧
        ∃ D' δ₀' δ' ε' : ℝ, StrongWindowParams D' δ₀' δ' ε' ∧ ∃ j₀' : ℕ,
          StrongWindows (fun j => Real.toNNReal (|β' j| / NlsGge.Signed.factorialWeight p b j))
            D' δ₀' δ' ε' j₀' ∧
          ∃ C' : ℝ≥0∞, C' < ⊤ ∧
            ∀ μ : Measure SmoothLocal, IsProbabilityMeasure μ →
              (∀ M : ℝ≥0∞,
                (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
                  ∑' j : ℕ, ((Real.toNNReal (|β' j| / NlsGge.Signed.factorialWeight p b j) : ℝ≥0) : ℝ≥0∞) *
                    weight p a b j * ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ M →
                (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
                  ∑' j : ℕ, weight p a b j *
                    ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ C' * (1 + M)) ∧
              (∀ M : ℝ≥0∞,
                (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
                  ∑' j : ℕ, weight p a b j *
                    ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ M →
                (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
                  ∑' j : ℕ, ((Real.toNNReal (|β' j| / NlsGge.Signed.factorialWeight p b j) : ℝ≥0) : ℝ≥0∞) *
                    weight p a b j * ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤
                  (Bc' : ℝ≥0∞) * M)))
    := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hCtop, hC⟩ := forward_class hp hb ha hlam D δ₀ δ ε hpar j₀
    exact ⟨C, hCtop, fun c hc hw μ hμ =>
      ⟨fun M hM => hC c hw μ hμ M hM, fun M hM => reverse_class c Bc hc μ M hM⟩⟩
  · intro hp2 β β' N hN
    have hadm : ∀ (x y : ℕ → ℝ), (∀ j, N ≤ j → y j = x j) →
        NlsGge.Signed.IsAdmissible p b x → NlsGge.Signed.IsAdmissible p b y := by
      intro x y hxy hx
      have h := ((NlsGge.Signed.admissible_finite_perturbation hp2 hb).1 x (fun j => y j - x j) N hx
        (fun j hj => by simp [hxy j hj])).1
      have e : (fun j => x j + (y j - x j)) = y := funext fun j => by ring
      rwa [e] at h
    have hiff : NlsGge.Signed.IsAdmissible p b β ↔ NlsGge.Signed.IsAdmissible p b β' :=
      ⟨hadm β β' hN, hadm β' β (fun j hj => (hN j hj).symm)⟩
    refine ⟨hiff, fun hβ => ?_⟩
    have hβ' := hiff.1 hβ
    obtain ⟨B, κ, R, hB0, hκ0, hR0, hbd, hsym⟩ := hβ'
    have hB' : ∀ j, Real.toNNReal (|β' j| / NlsGge.Signed.factorialWeight p b j) ≤ Real.toNNReal B :=
      fun j => Real.toNNReal_le_toNNReal
        ((div_le_iff₀ (NlsGge.Signed.factorialWeight_pos hb j)).2 (hbd j))
    obtain ⟨D', δ₀', δ', ε', hD', hδ₀', hδ', hε', j₀', hwin⟩ :=
      NlsGge.Signed.strong_coefficients_in_sqrt_windows hp2 hb (hiff.1 hβ) 0
    have hpar' : StrongWindowParams D' δ₀' δ' ε' := ⟨hD', hδ₀', hδ', hε'⟩
    have hW : StrongWindows (fun j => Real.toNNReal (|β' j| / NlsGge.Signed.factorialWeight p b j))
        D' δ₀' δ' ε' j₀' := by
      intro j hj
      obtain ⟨⟨T1, hT1, hc1⟩, ⟨T2, hT2, hc2⟩⟩ := hwin j hj
      refine ⟨T1, T2, fun k hk => ⟨?_, (hT1 k hk).2.2.1, (hT1 k hk).2.2.2⟩, hc1,
        fun k hk => ⟨?_, (hT2 k hk).2.2.1, (hT2 k hk).2.2.2⟩, hc2⟩
      · rw [Real.coe_toNNReal']; exact le_max_of_le_left (hT1 k hk).2.1
      · rw [Real.coe_toNNReal']; exact le_max_of_le_left (hT2 k hk).2.1
    obtain ⟨C, hCtop, hC⟩ := forward_class hp2.le hb ha hlam D' δ₀' δ' ε' hpar' j₀'
    exact ⟨Real.toNNReal B, hB', D', δ₀', δ', ε', hpar', j₀', hW, C, hCtop, fun μ hμ =>
      ⟨fun M hM => hC _ hW μ hμ M hM, fun M hM => reverse_class _ (Real.toNNReal B) hB' μ M hM⟩⟩

end NlsGge.InfiniteVolume.PositiveEnergy
