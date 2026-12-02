import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_016Core
import LiebLiniger.FixedPeriod.Quantum.WickFixedShiftSectorBound
import LiebLiniger.FixedPeriod.Atomic.Q6.Q6005TensorContinuity

/-! LLFP-Q2-018 (core): the two approximation estimates for compact Wick kernels and the
`ε/3`-argument that transfers a limit from approximating kernels to the limit kernel.

Source (frozen TeX, Lemma `fld:lem:Wigner`, eq. `fld:eq:compactWick`, proof lines 1023-1024): "For a
compact `A`, the kernels `P_d^{⊗q} A P_d^{⊗p}` converge in operator norm to `A`. The sector estimate
`eq:Wicksector` is uniform for each fixed `p,q` and bounded `ε_l N_l`; its classical counterpart on
the mass ball is `|b_A(u)| ≤ ‖A‖ M^{(p+q)/2}`. Approximation therefore proves `eq:compactWick` for
every compact kernel."

Contents (the carrier `(X, μ)` is arbitrary, as in `LLFP_Q2_016Core`):

* `wickKernelPolynomial_sub`, `wickKernelPolynomial_norm_le`: `b_{A-B} = b_A - b_B` and
  `|b_A(u)| ≤ ‖A‖ ‖u‖^{p+q}`;
* `continuous_pureSymmetricTensor`, `continuous_wickKernelPolynomial`: `u ↦ b_A(u)` is continuous;
* `fixedNSectorWickExpectation_sub`: the Wick expectation is linear in the kernel;
* `fixedNSectorWickExpectation_norm_le_uniform`: the quantum estimate (Q1-010 sector bound with the
  scaled counts `ε N ≤ M0`, `ε (N+q-p) ≤ M0 + q`): for `0 < ε ≤ 1`, `ε N ≤ M0`, unit `ψ`,
  `‖⟨ψ, Wick_ε(A) ψ⟩‖ ≤ (M0+q)^{(p+q)/2} ‖A‖`;
* `wickKernelPolynomial_sub_norm_le_ball`: the classical estimate on the mass ball;
* `tendsto_of_approximants`: the abstract `ε/3` argument. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2018

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-! ### Classical symbol `b_A` -/

omit [IsFiniteMeasure μ] in
/-- `b_{A-B} = b_A - b_B`. -/
theorem wickKernelPolynomial_sub {p q : ℕ} (A B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (u : Lp ℂ 2 μ) :
    wickKernelPolynomial μ (A - B) u = wickKernelPolynomial μ A u - wickKernelPolynomial μ B u := by
  simp [wickKernelPolynomial, inner_sub_right]

omit [IsFiniteMeasure μ] in
/-- `|b_A(u)| ≤ ‖A‖ ‖u‖^{p+q}`. -/
theorem wickKernelPolynomial_norm_le {p q : ℕ} (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (u : Lp ℂ 2 μ) : ‖wickKernelPolynomial μ A u‖ ≤ ‖A‖ * ‖u‖ ^ (p + q) := by
  unfold wickKernelPolynomial
  calc ‖inner ℂ (pureSymmetricTensor μ q u) (A (pureSymmetricTensor μ p u))‖
      ≤ ‖pureSymmetricTensor μ q u‖ * ‖A (pureSymmetricTensor μ p u)‖ := norm_inner_le_norm _ _
    _ ≤ ‖pureSymmetricTensor μ q u‖ * (‖A‖ * ‖pureSymmetricTensor μ p u‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ * ‖u‖ ^ (p + q) := by
        rw [LiebLiniger.FixedPeriod.RankOneTensor.pureSymmetricTensor_norm,
          LiebLiniger.FixedPeriod.RankOneTensor.pureSymmetricTensor_norm, pow_add]
        ring

omit [IsFiniteMeasure μ] in
/-- `u ↦ u^{⊗k}` is continuous into the symmetric sector. -/
theorem continuous_pureSymmetricTensor (k : ℕ) : Continuous (pureSymmetricTensor μ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hconst : ∀ u v : Lp ℂ 2 μ, pureSymmetricTensor μ 0 u = pureSymmetricTensor μ 0 v := by
      intro u v
      apply Subtype.ext
      change pureTensorL2 (ι := Fin 0) μ u = pureTensorL2 (ι := Fin 0) μ v
      rw [pureTensorL2_zero_eq_one, pureTensorL2_zero_eq_one]
    exact continuous_const.congr fun u => hconst 0 u
  · rw [continuous_iff_continuousAt]
    intro v
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hg : Continuous fun u : Lp ℂ 2 μ => (k : ℝ) * max ‖u‖ ‖v‖ ^ (k - 1) * ‖u - v‖ := by
      fun_prop
    have hg0 := hg.tendsto v
    simp only [sub_self, norm_zero, mul_zero] at hg0
    refine squeeze_zero (fun u => norm_nonneg _) (fun u => ?_) hg0
    exact LiebLiniger.FixedPeriod.RankOneTensor.pureSymmetricTensor_norm_sub_le μ k hk u v

omit [IsFiniteMeasure μ] in
/-- The classical symbol `b_A` is continuous on `ℋ`. -/
theorem continuous_wickKernelPolynomial {p q : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) :
    Continuous (wickKernelPolynomial μ A) := by
  unfold wickKernelPolynomial
  exact Continuous.inner (continuous_pureSymmetricTensor μ q)
    (A.continuous.comp (continuous_pureSymmetricTensor μ p))

omit [IsFiniteMeasure μ] in
/-- **Classical estimate on the mass ball.** If `‖u‖² ≤ M` then
`|b_A(u) - b_B(u)| ≤ M^{(p+q)/2} ‖A - B‖`. -/
theorem wickKernelPolynomial_sub_norm_le_ball {p q : ℕ}
    (A B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (M : ℝ) (u : Lp ℂ 2 μ)
    (hu : ‖u‖ ^ 2 ≤ M) :
    ‖wickKernelPolynomial μ A u - wickKernelPolynomial μ B u‖ ≤
      M ^ (((p : ℝ) + (q : ℝ)) / 2) * ‖A - B‖ := by
  have hM : 0 ≤ M := (sq_nonneg _).trans hu
  rw [← wickKernelPolynomial_sub]
  refine (wickKernelPolynomial_norm_le μ (A - B) u).trans ?_
  have hu' : ‖u‖ ≤ Real.sqrt M := Real.le_sqrt_of_sq_le hu
  have hpow : ‖u‖ ^ (p + q) ≤ M ^ (((p : ℝ) + (q : ℝ)) / 2) := by
    calc ‖u‖ ^ (p + q) ≤ (Real.sqrt M) ^ (p + q) := pow_le_pow_left₀ (norm_nonneg _) hu' _
      _ = M ^ (((p : ℝ) + (q : ℝ)) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hM]
        congr 1
        push_cast
        ring
  calc ‖A - B‖ * ‖u‖ ^ (p + q) ≤ ‖A - B‖ * M ^ (((p : ℝ) + (q : ℝ)) / 2) :=
        mul_le_mul_of_nonneg_left hpow (ContinuousLinearMap.opNorm_nonneg _)
    _ = _ := mul_comm _ _

/-! ### Quantum expectation -/

/-- The Wick expectation is additive in the kernel. -/
theorem fixedNSectorWickExpectation_add (ε : ℝ) {p q : ℕ}
    (A B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (N : ℕ) (ψ : SymmetricSector μ N) :
    fixedNSectorWickExpectation μ ε (A + B) N ψ =
      fixedNSectorWickExpectation μ ε A N ψ + fixedNSectorWickExpectation μ ε B N ψ := by
  classical
  let T : (SymmetricSector μ p →L[ℂ] SymmetricSector μ q) →ₗ[ℂ]
      Module.End ℂ (SourceFiniteParticleSpace μ) :=
    { toFun := fun A => sourceFiniteParticleWick μ ε A
      map_add' := fun A B => sourceFiniteParticleWick_add_kernel μ ε A B
      map_smul' := fun a A => sourceFiniteParticleWick_smul_kernel μ ε A a }
  have key : ∀ A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q,
      fixedNSectorWickExpectation μ ε A N ψ =
        sourceFixedNFiniteParticleExpectation μ N ψ (T A) := fun A =>
    (sourceFixedNFiniteParticleExpectation_wick μ ε A N ψ).symm
  rw [key, key, key, map_add T A B, map_add (sourceFixedNFiniteParticleExpectation μ N ψ) (T A) (T B)]

/-- The Wick expectation is linear (difference of two kernels). -/
theorem fixedNSectorWickExpectation_sub (ε : ℝ) {p q : ℕ}
    (A B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (N : ℕ) (ψ : SymmetricSector μ N) :
    fixedNSectorWickExpectation μ ε (A - B) N ψ =
      fixedNSectorWickExpectation μ ε A N ψ - fixedNSectorWickExpectation μ ε B N ψ := by
  have h := fixedNSectorWickExpectation_add μ ε (A - B) B N ψ
  have e : A - B + B = A := ContinuousLinearMap.ext fun x => by
    simp only [add_apply, sub_apply, sub_add_cancel]
  rw [e] at h
  rw [h]
  ring

/-- **Quantum estimate (Q1-010).** For `0 < ε ≤ 1`, `ε N ≤ M0` and a unit vector `ψ` of the
`N`-particle sector, `|⟨ψ, Wick_ε(A) ψ⟩| ≤ (M0+q)^{(p+q)/2} ‖A‖`, for every bounded kernel
`A : Sym^p → Sym^q`. -/
theorem fixedNSectorWickExpectation_norm_le_uniform (ε M0 : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {p q : ℕ} (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (N : ℕ)
    (hN : ε * (N : ℝ) ≤ M0) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    ‖fixedNSectorWickExpectation μ ε A N ψ‖ ≤ (M0 + (q : ℝ)) ^ (((p : ℝ) + (q : ℝ)) / 2) * ‖A‖ := by
  have hM0 : 0 ≤ M0 := (mul_nonneg hε.le (Nat.cast_nonneg N)).trans hN
  have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hC : 0 ≤ M0 + (q : ℝ) := add_nonneg hM0 hq
  have hn : ε * (N : ℝ) ≤ M0 + (q : ℝ) := hN.trans (by linarith)
  have hout : N + q - p ≤ N + q := by omega
  have hm : ε * ((N + q - p : ℕ) : ℝ) ≤ M0 + (q : ℝ) := by
    calc ε * ((N + q - p : ℕ) : ℝ) ≤ ε * ((N + q : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hout) hε.le
      _ = ε * (N : ℝ) + ε * (q : ℝ) := by push_cast; ring
      _ ≤ M0 + (q : ℝ) := add_le_add hN
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hε1 hq)
  exact (fixedNSectorWickExpectation_norm_le_opNorm μ ε A N ψ hψ).trans
    (wickSectorMap_norm_le_count_bound μ ε (M0 + (q : ℝ)) hε hC A N hn hm)

/-! ### The `ε/3`-argument -/

/-- If `a_l` is within `K1 δ_D` of `b_D(l)` eventually in `l` for each `D`, each `b_D` converges to
`c'_D`, `c'_D` is within `K2 δ_D` of `c`, and `δ_D → 0`, then `a_l → c`. -/
theorem tendsto_of_approximants {a : ℕ → ℂ} {b : ℕ → ℕ → ℂ} {c : ℂ} {c' : ℕ → ℂ}
    {δ : ℕ → ℝ} {K1 K2 : ℝ} (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hδ0 : ∀ D, 0 ≤ δ D)
    (hδ : Tendsto δ atTop (𝓝 0))
    (h1 : ∀ D, ∀ᶠ l in atTop, ‖a l - b D l‖ ≤ K1 * δ D)
    (h2 : ∀ D, Tendsto (b D) atTop (𝓝 (c' D)))
    (h3 : ∀ D, ‖c' D - c‖ ≤ K2 * δ D) :
    Tendsto a atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hK : 0 < K1 + K2 + 1 := by linarith
  have hDev : ∀ᶠ D in atTop, δ D < η / 2 / (K1 + K2 + 1) :=
    hδ.eventually (gt_mem_nhds (by positivity))
  obtain ⟨D, hD⟩ := hDev.exists
  have hsmall : (K1 + K2) * δ D < η / 2 := by
    have h := (lt_div_iff₀ hK).1 hD
    nlinarith [hδ0 D]
  have hb := (Metric.tendsto_nhds.1 (h2 D)) (η / 2) (by positivity)
  filter_upwards [h1 D, hb] with l hl hbl
  rw [dist_eq_norm] at hbl ⊢
  calc ‖a l - c‖ = ‖(a l - b D l) + (b D l - c' D) + (c' D - c)‖ := by ring_nf
    _ ≤ ‖a l - b D l‖ + ‖b D l - c' D‖ + ‖c' D - c‖ := norm_add₃_le
    _ < η := by
      have := h3 D
      nlinarith [hδ0 D]

end LLFPQ2018

end LiebLiniger.FixedPeriod.Quantum
end
