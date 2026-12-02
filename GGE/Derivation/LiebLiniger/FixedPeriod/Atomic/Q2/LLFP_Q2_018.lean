import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_018Core

/-! LLFP-Q2-018 (carrier-generic): extension of the Wick expectation limit from approximating
kernels to their norm limit.

Source (frozen TeX, Lemma `fld:lem:Wigner`, eq. `fld:eq:compactWick`, proof lines 1023-1024):
"For a compact `A`, the kernels `P_d^{⊗q} A P_d^{⊗p}` converge in operator norm to `A`. The sector
estimate is uniform for each fixed `p,q` and bounded `ε_l N_l`; its classical counterpart on the mass
ball is `|b_A(u)| ≤ ‖A‖ M^{(p+q)/2}`. Approximation therefore proves `eq:compactWick` for every
compact kernel."

* `quantum_error_bound_eventually`: eventually in `l`, for **all** bounded kernels `A, B` and all
  unit `N_l`-particle vectors, `|⟨ψ, Wick_{ε_l}(A) ψ⟩ - ⟨ψ, Wick_{ε_l}(B) ψ⟩| ≤ C ‖A - B‖` with the
  explicit constant `C = (M0 + q)^{(p+q)/2}`, `M0 = M + 1 > lim ε_l N_l` (the common eventual bound);
* `integral_wickKernelPolynomial_sub_norm_le`: the classical error `M^{(p+q)/2} ‖A - B‖` on the mass ball;
* `compact_extension_generic`: the limit for `A` follows from the limit for the approximants `A_D`
  with `‖A_D - A‖ → 0`, for any probability measure `P` carried by the mass ball. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2018

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

section Quantum

variable (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (𝓝 0)) (N : ℕ → ℕ) (M : ℝ)
  (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))

include hε hε0 hM

/-- **Quantum approximation error, uniform in `l`.** Eventually in `l`, for every pair of bounded
kernels `A, B : Sym^p →L Sym^q` and every unit `ψ ∈ Sym^{N_l}`,
`‖⟨ψ,Wick_{ε_l}(A)ψ⟩ - ⟨ψ,Wick_{ε_l}(B)ψ⟩‖ ≤ (M+1+q)^{(p+q)/2} ‖A - B‖`. -/
theorem quantum_error_bound_eventually (p q : ℕ) :
    ∀ᶠ l in atTop, ∀ (A B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
      (ψ : SymmetricSector μ (N l)), ‖ψ‖ = 1 →
      ‖fixedNSectorWickExpectation μ (ε l) A (N l) ψ -
          fixedNSectorWickExpectation μ (ε l) B (N l) ψ‖ ≤
        (M + 1 + (q : ℝ)) ^ (((p : ℝ) + (q : ℝ)) / 2) * ‖A - B‖ := by
  have h1 : ∀ᶠ l in atTop, ε l ≤ 1 := hε0.eventually (eventually_le_nhds one_pos)
  have h2 : ∀ᶠ l in atTop, ε l * (N l : ℝ) ≤ M + 1 :=
    hM.eventually (gt_mem_nhds (lt_add_one M)) |>.mono fun l hl => hl.le
  filter_upwards [h1, h2] with l hl1 hl2 A B ψ hψ
  rw [← fixedNSectorWickExpectation_sub]
  exact fixedNSectorWickExpectation_norm_le_uniform μ (ε l) (M + 1) (hε l) hl1 (A - B) (N l) hl2 ψ hψ

end Quantum

section Classical

variable [MeasurableSpace (Lp ℂ 2 μ)] [BorelSpace (Lp ℂ 2 μ)]

omit [SigmaFinite μ] [IsFiniteMeasure μ] in
/-- A probability measure of mass-ball support is carried a.e. by the ball. -/
theorem ae_sq_le_of_measure_eq_one (P : Measure (Lp ℂ 2 μ)) [IsProbabilityMeasure P] (M : ℝ)
    (hP : P {u | ‖u‖ ^ 2 ≤ M} = 1) : ∀ᵐ u ∂P, ‖u‖ ^ 2 ≤ M := by
  have hS : MeasurableSet {u : Lp ℂ 2 μ | ‖u‖ ^ 2 ≤ M} :=
    (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff hS).2 hP

omit [BorelSpace (Lp ℂ 2 μ)] [IsFiniteMeasure μ] in
/-- **Classical approximation error in the mean.** For a probability measure `P` carried by the mass
ball `{‖u‖² ≤ M}` and `P`-integrable symbols, `|∫ b_A dP - ∫ b_B dP| ≤ M^{(p+q)/2} ‖A - B‖`. -/
theorem integral_wickKernelPolynomial_sub_norm_le (P : Measure (Lp ℂ 2 μ)) [IsProbabilityMeasure P]
    (M : ℝ) (hball : ∀ᵐ u ∂P, ‖u‖ ^ 2 ≤ M) {p q : ℕ}
    (A B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (hA : Integrable (wickKernelPolynomial μ A) P) (hB : Integrable (wickKernelPolynomial μ B) P) :
    ‖(∫ u, wickKernelPolynomial μ A u ∂P) - ∫ u, wickKernelPolynomial μ B u ∂P‖ ≤
      M ^ (((p : ℝ) + (q : ℝ)) / 2) * ‖A - B‖ := by
  rw [← integral_sub hA hB]
  have h := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun u => wickKernelPolynomial μ A u - wickKernelPolynomial μ B u)
    (C := M ^ (((p : ℝ) + (q : ℝ)) / 2) * ‖A - B‖)
    (hball.mono fun u hu => wickKernelPolynomial_sub_norm_le_ball μ A B M u hu)
  simpa using h

/-- **Extension from approximants.** Let `P` be a probability measure on `ℋ` carried by the ball
`{‖u‖² ≤ M}`, let `ε_l → 0`, `ε_l N_l → M`, `ψ_l` unit vectors, and let `A_D` be bounded kernels with
`‖A_D - A‖ → 0` such that for every `D` the symbol `b_{A_D}` is `P`-integrable and
`⟨ψ_l, Wick_{ε_l}(A_D) ψ_l⟩ → ∫ b_{A_D} dP`. Then `b_A` is `P`-integrable and
`⟨ψ_l, Wick_{ε_l}(A) ψ_l⟩ → ∫ b_A dP`. -/
theorem compact_extension_generic (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (𝓝 0))
    (N : ℕ → ℕ) (M : ℝ) (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (ψ : ∀ l, SymmetricSector μ (N l)) (hψ : ∀ l, ‖ψ l‖ = 1)
    (P : Measure (Lp ℂ 2 μ)) [IsProbabilityMeasure P] (hball : ∀ᵐ u ∂P, ‖u‖ ^ 2 ≤ M)
    {p q : ℕ} (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (AD : ℕ → SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (hAD : Tendsto (fun D => ‖AD D - A‖) atTop (𝓝 0))
    (hgood : ∀ D, Integrable (wickKernelPolynomial μ (AD D)) P ∧
      Tendsto (fun l => fixedNSectorWickExpectation μ (ε l) (AD D) (N l) (ψ l)) atTop
        (𝓝 (∫ u, wickKernelPolynomial μ (AD D) u ∂P))) :
    Integrable (wickKernelPolynomial μ A) P ∧
      Tendsto (fun l => fixedNSectorWickExpectation μ (ε l) A (N l) (ψ l)) atTop
        (𝓝 (∫ u, wickKernelPolynomial μ A u ∂P)) := by
  have hM0 : 0 ≤ M :=
    ge_of_tendsto hM (Eventually.of_forall fun l => mul_nonneg (hε l).le (Nat.cast_nonneg _))
  -- integrability of `b_A`
  have hintA : Integrable (wickKernelPolynomial μ A) P := by
    have hdiff : Integrable (fun u => wickKernelPolynomial μ A u -
        wickKernelPolynomial μ (AD 0) u) P := by
      refine Integrable.mono' (integrable_const (M ^ (((p : ℝ) + (q : ℝ)) / 2) * ‖A - AD 0‖)) ?_ ?_
      · exact ((continuous_wickKernelPolynomial μ A).sub
          (continuous_wickKernelPolynomial μ (AD 0))).aestronglyMeasurable
      · exact hball.mono fun u hu => wickKernelPolynomial_sub_norm_le_ball μ A (AD 0) M u hu
    exact (hdiff.add (hgood 0).1).congr (Eventually.of_forall fun u => sub_add_cancel _ _)
  refine ⟨hintA, ?_⟩
  have hquant := quantum_error_bound_eventually μ ε hε hε0 N M hM p q
  refine tendsto_of_approximants (a := fun l => fixedNSectorWickExpectation μ (ε l) A (N l) (ψ l))
    (b := fun D l => fixedNSectorWickExpectation μ (ε l) (AD D) (N l) (ψ l))
    (c' := fun D => ∫ u, wickKernelPolynomial μ (AD D) u ∂P)
    (δ := fun D => ‖AD D - A‖)
    (K1 := (M + 1 + (q : ℝ)) ^ (((p : ℝ) + (q : ℝ)) / 2))
    (K2 := M ^ (((p : ℝ) + (q : ℝ)) / 2))
    (Real.rpow_nonneg (by have := Nat.cast_nonneg (α := ℝ) q; linarith) _)
    (Real.rpow_nonneg hM0 _)
    (fun D => ContinuousLinearMap.opNorm_nonneg _) hAD ?_ (fun D => (hgood D).2) ?_
  · intro D
    filter_upwards [hquant] with l hl
    have h := hl A (AD D) (ψ l) (hψ l)
    rwa [norm_sub_rev A (AD D)] at h
  · intro D
    exact integral_wickKernelPolynomial_sub_norm_le μ P M hball (AD D) A (hgood D).1 hintA

end Classical

end LLFPQ2018

end LiebLiniger.FixedPeriod.Quantum
end
