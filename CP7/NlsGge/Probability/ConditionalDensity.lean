import Mathlib

/-! PB-16 production module: jointly measurable conditional density (spec thm:PB-16).

Route: R := Kernel.rnDeriv K (const p) (Mathlib kernel Radon–Nikodym derivative). The source's
representative is k := R with the infinite-density set set to zero; Kernel.rnDeriv_lt_top gives
R < ∞ p-a.e. for every fibre, so k = R p-a.e. and all fibre identities transfer to k. The marginal
identity uses Tonelli, Measure.bind_apply and a.e. identification with the constant one. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NlsGge.Probability

theorem measurable_conditional_density {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace X]
    (K : Kernel Y X) [IsMarkovKernel K]
    (ν : Measure Y) [IsProbabilityMeasure ν] (p : Measure X) [IsProbabilityMeasure p]
    (hac : ∀ᵐ y ∂ν, K y ≪ p) :
    ∃ k : Y → X → ℝ≥0∞, (∀ y x, k y x < ∞) ∧
      Measurable (fun q : Y × X => k q.1 q.2) ∧
      (∀ᵐ y ∂ν, (∀ A : Set X, MeasurableSet A → K y A = ∫⁻ x in A, k y x ∂p) ∧
        ∫⁻ x, k y x ∂p = 1) ∧
      (ν.bind (fun y => K y) = p → ∀ᵐ x ∂p, ∫⁻ y, k y x ∂ν = 1) := by
  set R : Y → X → ℝ≥0∞ := fun y x => (K.rnDeriv (Kernel.const Y p)) y x with hR
  have hRmeas : Measurable (fun q : Y × X => R q.1 q.2) :=
    Kernel.measurable_rnDeriv K (Kernel.const Y p)
  -- finite representative: zero on the infinite-density set
  set k : Y → X → ℝ≥0∞ := fun y x => if R y x = ∞ then 0 else R y x with hk
  have hkfin : ∀ y x, k y x < ∞ := by
    intro y x
    by_cases h : R y x = ∞
    · simp [hk, h]
    · simp [hk, h]
      exact lt_top_iff_ne_top.2 h
  have hkmeas : Measurable (fun q : Y × X => k q.1 q.2) := by
    have hset : MeasurableSet {q : Y × X | R q.1 q.2 = ∞} :=
      hRmeas (measurableSet_singleton ∞)
    exact Measurable.ite hset measurable_const hRmeas
  -- k = R p-a.e. on each fibre (R < ∞ p-a.e. by Mathlib)
  have hkR : ∀ y, ∀ᵐ x ∂p, k y x = R y x := by
    intro y
    have hlt := Kernel.rnDeriv_lt_top K (Kernel.const Y p) (a := y)
    rw [Kernel.const_apply] at hlt
    filter_upwards [hlt] with x hx
    have hx' : R y x ≠ ∞ := hx.ne
    simp [hk, hx']
  -- joint density on each fibre where `K y ≪ p`
  have hfibre : ∀ᵐ y ∂ν, ∀ A : Set X, MeasurableSet A → K y A = ∫⁻ x in A, R y x ∂p := by
    filter_upwards [hac] with y hy
    intro A hA
    have hw := Kernel.withDensity_rnDeriv_eq (κ := K) (η := Kernel.const Y p) hy
    rw [← hw, Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv K (Kernel.const Y p)),
      Kernel.const_apply, withDensity_apply _ hA]
  refine ⟨k, hkfin, hkmeas, ?_, ?_⟩
  · filter_upwards [hfibre, hac] with y hy hy'
    have hR1 : ∫⁻ x, R y x ∂p = 1 := by
      have := hy Set.univ MeasurableSet.univ
      rw [measure_univ, setLIntegral_univ] at this
      exact this.symm
    refine ⟨fun A hA => (hy A hA).trans (lintegral_congr_ae (ae_restrict_of_ae (hkR y))).symm, ?_⟩
    exact (lintegral_congr_ae (hkR y)).trans hR1
  · intro hbind
    have hfibreK : ∀ᵐ y ∂ν, ∀ A : Set X, MeasurableSet A → K y A = ∫⁻ x in A, k y x ∂p := by
      filter_upwards [hfibre] with y hy
      intro A hA
      exact (hy A hA).trans (lintegral_congr_ae (ae_restrict_of_ae (hkR y))).symm
    set g : X → ℝ≥0∞ := fun x => ∫⁻ y, k y x ∂ν with hg
    have hgmeas : Measurable g := by
      have h2 : Measurable (fun q : X × Y => k q.2 q.1) := hkmeas.comp measurable_swap
      exact h2.lintegral_prod_right'
    have hset : ∀ A : Set X, MeasurableSet A → ∫⁻ x in A, g x ∂p = ∫⁻ x in A, (1 : ℝ≥0∞) ∂p := by
      intro A hA
      calc ∫⁻ x in A, g x ∂p = ∫⁻ x, ∫⁻ y, k y x ∂ν ∂(p.restrict A) := rfl
        _ = ∫⁻ y, ∫⁻ x, k y x ∂(p.restrict A) ∂ν :=
          lintegral_lintegral_swap ((hkmeas.comp measurable_swap).aemeasurable)
        _ = ∫⁻ y, K y A ∂ν := lintegral_congr_ae (by
              filter_upwards [hfibreK] with y hy
              exact (hy A hA).symm)
        _ = (ν.bind fun y => K y) A := (Measure.bind_apply hA (Kernel.aemeasurable K)).symm
        _ = p A := by rw [hbind]
        _ = ∫⁻ x in A, (1 : ℝ≥0∞) ∂p := by simp
    have hae := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hgmeas measurable_const
      (fun A hA _ => hset A hA)
    filter_upwards [hae] with x hx
    exact hx

end NlsGge.Probability

