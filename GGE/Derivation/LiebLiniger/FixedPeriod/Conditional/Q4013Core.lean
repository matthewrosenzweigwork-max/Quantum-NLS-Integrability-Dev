/-
`LLFP-Q4-013` (contract-free core): "C1 approximation passes bracket integrals".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.1142.

Statement.  Let `ν` be a finite (probability) Borel measure on the physical one-particle space `Lp ℂ 2 μ` supported on a compact `K`
(`ν Kᶜ = 0`, resp. `ν K = 1`), `τ` of class `C¹` (real Fréchet) with `sup_K ‖Dτ‖ < ∞`, and `b_j → b` in `C¹` uniformly on `K`.
Then `∫ {τ, b_j} dν → ∫ {τ, b} dν`, where `{·,·}` is the accepted canonical real Poisson bracket `q4001CanonicalRealPoisson`
(Q4-001 / Q1-008-consumer carrier: real Fréchet derivatives, real Riesz gradients, `{z, z̄} = 1/i`).

Proof (the three steps of the record).  (1) `{f,g}(u)` is the bilinear form `q4013Pairing (Df u) (Dg u)` of the two real derivatives and
`‖q4013Pairing A B‖ ≤ ‖A‖ ‖B‖` (constant `1`).  (2) hence `|{τ,b_j}(u) - {τ,b}(u)| ≤ sup_K‖Dτ‖ · sup_K ‖Db_j - Db‖ → 0` uniformly on `K`.
(3) `ν` finite with `ν Kᶜ = 0` and the integrands continuous and bounded on `K` (hence integrable) give
`|∫{τ,b_j} - ∫{τ,b}| ≤ ν(univ) · sup_K‖Dτ‖ · sup_K‖Db_j - Db‖`.

No contract field and no Birkhoff/NLS provider is used: the whole file is contract-free.
-/
import LiebLiniger.FixedPeriod.Quantum.Q4001FirstContractionReal

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open LiebLiniger.FixedPeriod.Quantum
open scoped Topology

section Core

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- The two real Riesz gradients `x = ∇Re g(u)`, `y = ∇Im g(u)` enter the bracket only through this expression
(`q4013_poisson_eq_pairing`); it is real-linear in `(x, y)`. -/
def q4013Pairing (A : Lp ℂ 2 μ →L[ℝ] ℂ) (x y : Lp ℂ 2 μ) : ℂ :=
  -(1 / 2 : ℂ) * (A (Complex.I • x) + Complex.I * A (Complex.I • y))

/-- The accepted bracket `{f, g}(u)` is the pairing of `Df(u)` with the real Riesz gradients of `Dg(u)` (definitional). -/
theorem q4013_poisson_eq_pairing (f g : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) :
    q4001CanonicalRealPoisson μ f g u =
      q4013Pairing μ (fderiv ℝ f u) (q4001RealGradientRe μ g u) (q4001RealGradientIm μ g u) := rfl

theorem q4013Pairing_sub (A : Lp ℂ 2 μ →L[ℝ] ℂ) (x y x' y' : Lp ℂ 2 μ) :
    q4013Pairing μ A (x - x') (y - y') = q4013Pairing μ A x y - q4013Pairing μ A x' y' := by
  unfold q4013Pairing
  simp only [map_sub, smul_sub]
  ring

/-- Norm bound of the pairing: constant `1/2 + 1/2`. -/
theorem q4013Pairing_norm_le (A : Lp ℂ 2 μ →L[ℝ] ℂ) {x y : Lp ℂ 2 μ} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖q4013Pairing μ A x y‖ ≤ ‖A‖ * r := by
  have key : ∀ x : Lp ℂ 2 μ, ‖x‖ ≤ r → ‖A (Complex.I • x)‖ ≤ ‖A‖ * r := fun x hx =>
    (A.le_opNorm _).trans (by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have h1 := key _ hx
  have h2 := key _ hy
  unfold q4013Pairing
  rw [norm_mul, norm_neg]
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hh]
  calc 1 / 2 * ‖A (Complex.I • x) + Complex.I * A (Complex.I • y)‖
      ≤ 1 / 2 * (‖A (Complex.I • x)‖ + ‖A (Complex.I • y)‖) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ 1 / 2 * (‖A‖ * r + ‖A‖ * r) := by gcongr
    _ = ‖A‖ * r := by ring

section Riesz
open scoped ClosedSubmodule ComplexConjugate

theorem q4013_gradRe_inner (g : Lp ℂ 2 μ → ℂ) (u v : Lp ℂ 2 μ) :
    @inner ℝ (Lp ℂ 2 μ) InnerProductSpace.toInner (q4001RealGradientRe μ g u) v = (fderiv ℝ g u v).re := by
  unfold q4001RealGradientRe
  exact InnerProductSpace.toDual_symm_apply

theorem q4013_gradIm_inner (g : Lp ℂ 2 μ → ℂ) (u v : Lp ℂ 2 μ) :
    @inner ℝ (Lp ℂ 2 μ) InnerProductSpace.toInner (q4001RealGradientIm μ g u) v = (fderiv ℝ g u v).im := by
  unfold q4001RealGradientIm
  exact InnerProductSpace.toDual_symm_apply

/-- A vector whose real inner product with every `v` is a component of `D v` has norm at most `‖D‖`. -/
theorem q4013_norm_le_of_inner (x : Lp ℂ 2 μ) (D : Lp ℂ 2 μ →L[ℝ] ℂ) (P : ℂ → ℝ)
    (hP : ∀ z, ‖P z‖ ≤ ‖z‖) (h : ∀ v, @inner ℝ (Lp ℂ 2 μ) InnerProductSpace.toInner x v = P (D v)) : ‖x‖ ≤ ‖D‖ := by
  have h1 : ‖x‖ * ‖x‖ ≤ ‖D‖ * ‖x‖ := by
    calc ‖x‖ * ‖x‖ = @inner ℝ (Lp ℂ 2 μ) InnerProductSpace.toInner x x := (real_inner_self_eq_norm_mul_norm x).symm
      _ = P (D x) := h x
      _ ≤ ‖P (D x)‖ := le_abs_self _
      _ ≤ ‖D x‖ := hP _
      _ ≤ ‖D‖ * ‖x‖ := D.le_opNorm x
  rcases (norm_nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h1 hpos

theorem q4013_gradRe_sub_norm_le (g g' : Lp ℂ 2 μ → ℂ) (u u' : Lp ℂ 2 μ) :
    ‖q4001RealGradientRe μ g u - q4001RealGradientRe μ g' u'‖ ≤ ‖fderiv ℝ g u - fderiv ℝ g' u'‖ :=
  q4013_norm_le_of_inner μ _ _ Complex.re (fun z => by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z)
    (fun v => by
      rw [inner_sub_left, q4013_gradRe_inner, q4013_gradRe_inner]
      simp)

theorem q4013_gradIm_sub_norm_le (g g' : Lp ℂ 2 μ → ℂ) (u u' : Lp ℂ 2 μ) :
    ‖q4001RealGradientIm μ g u - q4001RealGradientIm μ g' u'‖ ≤ ‖fderiv ℝ g u - fderiv ℝ g' u'‖ :=
  q4013_norm_le_of_inner μ _ _ Complex.im (fun z => by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z)
    (fun v => by
      rw [inner_sub_left, q4013_gradIm_inner, q4013_gradIm_inner]
      simp)

end Riesz

/-- **The Poisson bracket is a continuous bilinear contraction of the real derivatives**:
`|{f,g}(u) - {f,g'}(u)| ≤ ‖Df(u)‖ · ‖Dg(u) - Dg'(u)‖` (constant `1`). -/
theorem q4013_poisson_sub_norm_le (f g g' : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) :
    ‖q4001CanonicalRealPoisson μ f g u - q4001CanonicalRealPoisson μ f g' u‖ ≤
      ‖fderiv ℝ f u‖ * ‖fderiv ℝ g u - fderiv ℝ g' u‖ := by
  rw [q4013_poisson_eq_pairing, q4013_poisson_eq_pairing, ← q4013Pairing_sub]
  exact q4013Pairing_norm_le μ _ (q4013_gradRe_sub_norm_le μ g g' u u) (q4013_gradIm_sub_norm_le μ g g' u u)

/-- Continuity of the bracket of two `C¹` functions. -/
theorem q4013_poisson_continuous {f g : Lp ℂ 2 μ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Continuous (q4001CanonicalRealPoisson μ f g) := by
  have hf' : Continuous (fun u => fderiv ℝ f u) := hf.continuous_fderiv one_ne_zero
  have hg' : Continuous (fun u => fderiv ℝ g u) := hg.continuous_fderiv one_ne_zero
  have hre : Continuous (q4001RealGradientRe μ g) := by
    rw [Metric.continuous_iff]
    intro b ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 hg' b ε hε
    refine ⟨δ, hδ, fun a ha => ?_⟩
    rw [dist_eq_norm]
    exact (q4013_gradRe_sub_norm_le μ g g a b).trans_lt (by rw [← dist_eq_norm]; exact hδ' a ha)
  have him : Continuous (q4001RealGradientIm μ g) := by
    rw [Metric.continuous_iff]
    intro b ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 hg' b ε hε
    refine ⟨δ, hδ, fun a ha => ?_⟩
    rw [dist_eq_norm]
    exact (q4013_gradIm_sub_norm_le μ g g a b).trans_lt (by rw [← dist_eq_norm]; exact hδ' a ha)
  have h1 := hf'.clm_apply (hre.const_smul Complex.I : Continuous fun u => Complex.I • q4001RealGradientRe μ g u)
  have h2 := hf'.clm_apply (him.const_smul Complex.I : Continuous fun u => Complex.I • q4001RealGradientIm μ g u)
  exact continuous_const.mul (h1.add (continuous_const.mul h2))

variable [MeasurableSpace (Lp ℂ 2 μ)] [BorelSpace (Lp ℂ 2 μ)]

/-- Integrability of the bracket of two `C¹` functions against a finite measure supported on a compact set. -/
theorem q4013_poisson_integrable {ν : Measure (Lp ℂ 2 μ)} [IsFiniteMeasure ν] {K : Set (Lp ℂ 2 μ)}
    (hK : IsCompact K) (hsupp : ν Kᶜ = 0) {f g : Lp ℂ 2 μ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Integrable (q4001CanonicalRealPoisson μ f g) ν := by
  have hc := q4013_poisson_continuous μ hf hg
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine Integrable.of_bound hc.aestronglyMeasurable C ?_
  have hae : ∀ᵐ u ∂ν, u ∈ K := by
    rw [ae_iff]; exact hsupp
  filter_upwards [hae] with u hu using hC u hu

/-- **`LLFP-Q4-013`, contract-free core** (derivative form).  `ν` finite on `Lp ℂ 2 μ`, `ν Kᶜ = 0`, `K` compact, `τ, b_j, b` of class `C¹`
(real Fréchet), `‖Dτ‖ ≤ C` on `K`, and `D b_j → D b` uniformly on `K`.  Then `∫ {τ, b_j} dν → ∫ {τ, b} dν`. -/
theorem q4013_tendsto_integral_poisson {ν : Measure (Lp ℂ 2 μ)} [IsFiniteMeasure ν] {K : Set (Lp ℂ 2 μ)}
    (hK : IsCompact K) (hsupp : ν Kᶜ = 0) {τ : Lp ℂ 2 μ → ℂ} (hτ : ContDiff ℝ 1 τ) {C : ℝ}
    (hC : ∀ u ∈ K, ‖fderiv ℝ τ u‖ ≤ C) {bseq : ℕ → Lp ℂ 2 μ → ℂ} {b : Lp ℂ 2 μ → ℂ}
    (hbseq : ∀ j, ContDiff ℝ 1 (bseq j)) (hb : ContDiff ℝ 1 b)
    (hconv : TendstoUniformlyOn (fun j u => fderiv ℝ (bseq j) u) (fun u => fderiv ℝ b u) atTop K) :
    Tendsto (fun j => ∫ u, q4001CanonicalRealPoisson μ τ (bseq j) u ∂ν) atTop
      (𝓝 (∫ u, q4001CanonicalRealPoisson μ τ b u ∂ν)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hν0 : 0 ≤ ν.real univ := measureReal_nonneg
  have hC' : 0 ≤ max C 0 := le_max_right _ _
  have hM : 0 < max C 0 * ν.real univ + 1 := by positivity
  have hε : 0 < δ / (2 * (max C 0 * ν.real univ + 1)) := by positivity
  have hev := (Metric.tendstoUniformlyOn_iff.1 hconv) _ hε
  have hae : ∀ᵐ u ∂ν, u ∈ K := by
    rw [ae_iff]; exact hsupp
  filter_upwards [hev] with j hj
  have hint := q4013_poisson_integrable μ hK hsupp hτ (hbseq j)
  have hint0 := q4013_poisson_integrable μ hK hsupp hτ hb
  rw [dist_eq_norm, ← integral_sub hint hint0]
  have hb' := norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun u => q4001CanonicalRealPoisson μ τ (bseq j) u - q4001CanonicalRealPoisson μ τ b u)
    (C := max C 0 * (δ / (2 * (max C 0 * ν.real univ + 1)))) (by
      filter_upwards [hae] with u hu
      refine (q4013_poisson_sub_norm_le μ τ (bseq j) b u).trans ?_
      refine mul_le_mul ((hC u hu).trans (le_max_left _ _)) ?_ (norm_nonneg _) hC'
      have := hj u hu
      rw [dist_comm, dist_eq_norm] at this
      exact this.le)
  refine lt_of_le_of_lt hb' ?_
  have hle : max C 0 * ν.real univ ≤ max C 0 * ν.real univ + 1 := by linarith
  calc max C 0 * (δ / (2 * (max C 0 * ν.real univ + 1))) * ν.real univ
      = (max C 0 * ν.real univ) * δ / (2 * (max C 0 * ν.real univ + 1)) := by ring
    _ ≤ (max C 0 * ν.real univ + 1) * δ / (2 * (max C 0 * ν.real univ + 1)) := by gcongr
    _ = δ / 2 := by field_simp
    _ < δ := by linarith

end Core

end LiebLiniger.FixedPeriod.Conditional
