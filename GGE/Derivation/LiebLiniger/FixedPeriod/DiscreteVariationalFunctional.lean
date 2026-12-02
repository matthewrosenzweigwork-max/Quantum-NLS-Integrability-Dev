import LiebLiniger.FixedPeriod.PhysicalQuantileCore
import LiebLiniger.FixedPeriod.Spectral.BetheMinimizer
import Mathlib.MeasureTheory.Integral.Prod

/-! S3-006: the exact regularized functional on the actual equal cells,
including the diagonal correction and the canonical finite Bethe minimizer. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace LiebLiniger.FixedPeriod.DiscreteVariational

open PhysicalQuantiles CellAveragingCandidate

lemma step_sub {N : ℕ} (x p : Fin N → ℝ) :
    step (x - p) = fun t => step x t - step p t := by
  funext t
  simp only [step, Pi.sub_apply, Set.indicator_sub, Finset.sum_sub_distrib]

lemma quadratic_step_integrable {N : ℕ} (x p : Fin N → ℝ) :
    Integrable (fun t => (step x t - step p t) ^ 2) unitMeasure :=
  ((step_memLp x 2).sub (step_memLp p 2)).integrable_sq

lemma quadratic_step_integral {N : ℕ} (hN : 0 < N) (x p : Fin N → ℝ) :
    (∫ t, (step x t - step p t) ^ 2 ∂unitMeasure) =
      (1 / (N : ℝ)) * ∑ a, (x a - p a) ^ 2 := by
  have h := integral_step_comp hN (x - p) (fun u : ℝ => u ^ 2)
  simpa only [step_sub, Pi.sub_apply] using h

/-- Every finite cell composition is integrable before the iterated integral
is evaluated; no regularity of the finite table G is required. -/
lemma step_pair_inner_integrable {N : ℕ} (hN : 0 < N)
    (x y : Fin N → ℝ) (G : ℝ → ℝ → ℝ) (t : ℝ) :
    Integrable (fun s => G (step x t) (step y s)) unitMeasure :=
  (step_comp_memLp hN y (G (step x t)) 1).integrable (by norm_num)

lemma step_pair_outer_integrable {N : ℕ} (hN : 0 < N)
    (x y : Fin N → ℝ) (G : ℝ → ℝ → ℝ) :
    Integrable (fun t => ∫ s, G (step x t) (step y s) ∂unitMeasure) unitMeasure := by
  have heq : (fun t => ∫ s, G (step x t) (step y s) ∂unitMeasure) =
      fun t => (1 / (N : ℝ)) * ∑ b, G (step x t) (y b) := by
    funext t
    exact integral_step_comp hN y (G (step x t))
  rw [heq]
  exact (step_comp_memLp hN x (fun u => (1 / (N : ℝ)) * ∑ b, G u (y b)) 1).integrable
    (by norm_num)

lemma step_pair_integral {N : ℕ} (hN : 0 < N) (x y : Fin N → ℝ) (G : ℝ → ℝ → ℝ) :
    (∫ t, ∫ s, G (step x t) (step y s) ∂unitMeasure ∂unitMeasure) =
      (1 / (N : ℝ)) ^ 2 * ∑ a, ∑ b, G (x a) (y b) := by
  have heq : (fun t => ∫ s, G (step x t) (step y s) ∂unitMeasure) =
      fun t => (1 / (N : ℝ)) * ∑ b, G (step x t) (y b) := by
    funext t
    exact integral_step_comp hN y (G (step x t))
  rw [heq, integral_step_comp hN x (fun u => (1 / (N : ℝ)) * ∑ b, G u (y b))]
  rw [← Finset.mul_sum]
  ring

lemma step_measurable {N : ℕ} (x : Fin N → ℝ) : Measurable (step x) := by
  exact Finset.measurable_sum Finset.univ
    (fun _ _ => measurable_const.indicator measurableSet_Ioc)

lemma ell_step_product_integrable {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (x : Fin N → ℝ) :
    Integrable (fun z : ℝ × ℝ => ell ε |step x z.1 - step x z.2|)
      (unitMeasure.prod unitMeasure) := by
  have hell : Continuous (fun r : ℝ => ell ε |r|) :=
    (ell_continuousOn hε).comp_continuous continuous_abs (fun r => abs_nonneg r)
  have hmeas : Measurable (fun z : ℝ × ℝ => ell ε |step x z.1 - step x z.2|) :=
    hell.measurable.comp (((step_measurable x).comp measurable_fst).sub
      ((step_measurable x).comp measurable_snd))
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
  constructor
  · exact Eventually.of_forall (step_pair_inner_integrable hN x x (fun u v => ell ε |u - v|))
  · have heq : (fun t => ∫ s, ‖ell ε |step x t - step x s|‖ ∂unitMeasure) =
        fun t => (1 / (N : ℝ)) * ∑ b, ‖ell ε |step x t - x b|‖ := by
      funext t
      exact integral_step_comp hN x (fun v => ‖ell ε |step x t - v|‖)
    rw [heq]
    exact (step_comp_memLp hN x
      (fun u => (1 / (N : ℝ)) * ∑ b, ‖ell ε |u - x b|‖) 1).integrable (by norm_num)

/-- A symmetric finite interaction consists of its diagonal and twice the
strict upper triangle; the two orientations are counted exactly once. -/
lemma symmetric_double_sum {N : ℕ} (K : Fin N → Fin N → ℝ)
    (hsymm : ∀ a b, K a b = K b a) :
    (∑ a, ∑ b, K a b) = (∑ a, K a a) +
      2 * ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), K a b := by
  classical
  have hp (a b : Fin N) : K a b =
      (if a = b then K a a else 0) +
        (if a < b then K a b else 0) + (if b < a then K a b else 0) := by
    rcases lt_trichotomy a b with hab | hab | hab
    · simp only [if_neg hab.ne, if_pos hab, if_neg (not_lt_of_ge hab.le), zero_add, add_zero]
    · subst b
      simp
    · simp only [if_neg hab.ne', if_neg (not_lt_of_ge hab.le), if_pos hab, add_zero, zero_add]
  have hdiag (a : Fin N) : (∑ b : Fin N, if a = b then K a a else 0) = K a a := by simp
  have hmain : (∑ a, ∑ b, K a b) =
      (∑ a, K a a) + (∑ a, ∑ b, if a < b then K a b else 0) +
        (∑ a, ∑ b, if b < a then K a b else 0) := by
    calc
      _ = ∑ a, ∑ b, ((if a = b then K a a else 0) +
          (if a < b then K a b else 0) + (if b < a then K a b else 0)) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hp a b))
      _ = _ := by simp only [Finset.sum_add_distrib, hdiag]
  have hswap : (∑ a, ∑ b, if b < a then K a b else 0) =
      ∑ a, ∑ b, if a < b then K a b else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hsymm b a]
  rw [hmain, hswap]
  simp only [Finset.sum_filter]
  ring

lemma ell_double_sum {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : Fin N → ℝ) (hx : Monotone x) :
    (∑ a, ∑ b, ell ε |x a - x b|) =
      (N : ℝ) * (Real.log ε - 1) + 2 * pairLogSum ε x := by
  have hs := symmetric_double_sum (fun a b => ell ε |x a - x b|)
    (fun a b => by rw [abs_sub_comm (x a) (x b)])
  have hu : (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), ell ε |x a - x b|) =
      pairLogSum ε x := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b hb
    rw [abs_sub_comm (x a) (x b), abs_of_nonneg (sub_nonneg.mpr (hx (Finset.mem_filter.mp hb).2.le))]
  rw [hs, hu]
  simp only [sub_self, abs_zero, ell_zero hε, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- The literal source normalized functional. All identities below are on
actual equal-cell functions and prove integrability before evaluating it. -/
def cellFunctional {N : ℕ} (L ε : ℝ) (p : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  L / 2 * (∫ t, (f t - step p t) ^ 2 ∂unitMeasure) -
    ε * N * (∫ t, ∫ s, ell ε |f t - f s| ∂unitMeasure ∂unitMeasure)

/-- The exact diagonal correction is ε(log ε−1), with no factor of N left. -/
theorem cell_functional_identity {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (L : ℝ) (p x : Fin N → ℝ) (hx : Monotone x) :
    cellFunctional L ε p (step x) = finiteEnergy L ε p x / N - ε * (Real.log ε - 1) := by
  have hNr : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hquad := quadratic_step_integrable x p
  have hinter := ell_step_product_integrable hN hε x
  rw [cellFunctional, quadratic_step_integral hN x p,
    step_pair_integral hN x x (fun u v => ell ε |u - v|), ell_double_sum hε x hx]
  unfold finiteEnergy
  field_simp [hNr]
  <;> ring

lemma cellFunctional_congr {N : ℕ} (L ε : ℝ) (p : Fin N → ℝ)
    {f g : ℝ → ℝ} (hfg : f =ᵐ[unitMeasure] g) :
    cellFunctional L ε p f = cellFunctional L ε p g := by
  unfold cellFunctional
  congr 1
  · congr 1
    apply integral_congr_ae
    filter_upwards [hfg] with t ht
    rw [ht]
  · congr 1
    apply integral_congr_ae
    filter_upwards [hfg] with t ht
    apply integral_congr_ae
    filter_upwards [hfg] with s hs
    rw [ht, hs]

/-- The structural source domain: ordered vectors on the actual equal cells,
with the usual AE identification of quantile functions. -/
def CellMonotone (N : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ x : Fin N → ℝ, Monotone x ∧ f =ᵐ[unitMeasure] step x

/-- Every member of the literal cell domain has both finite functional terms,
including the interaction as an integrable function on the product space. -/
lemma CellMonotone.integrable_terms {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : CellMonotone N f) (p : Fin N → ℝ) :
    Integrable (fun t => (f t - step p t) ^ 2) unitMeasure ∧
      Integrable (fun z : ℝ × ℝ => ell ε |f z.1 - f z.2|)
        (unitMeasure.prod unitMeasure) := by
  obtain ⟨x, _hx, hfx⟩ := hf
  have hfst : (fun z : ℝ × ℝ => f z.1) =ᵐ[unitMeasure.prod unitMeasure]
      fun z => step x z.1 := Measure.quasiMeasurePreserving_fst.ae_eq_comp hfx
  have hsnd : (fun z : ℝ × ℝ => f z.2) =ᵐ[unitMeasure.prod unitMeasure]
      fun z => step x z.2 := Measure.quasiMeasurePreserving_snd.ae_eq_comp hfx
  constructor
  · apply (quadratic_step_integrable x p).congr
    filter_upwards [hfx] with t ht
    rw [ht]
  · apply (ell_step_product_integrable hN hε x).congr
    filter_upwards [hfst, hsnd] with z hz₁ hz₂
    rw [hz₁, hz₂]

theorem canonical_step_minimizes {N : ℕ} (hN : 0 < N) {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (p : Fin N → ℝ) (hp : Monotone p)
    (x : Fin N → ℝ) (hx : Monotone x) :
    cellFunctional L ε p (step (Spectral.auxiliaryRoots L ε hL hε p hp)) ≤
      cellFunctional L ε p (step x) := by
  have hk := Spectral.auxiliaryRoots_spec L ε hL hε p hp
  have hmin := ordered_bethe_zero_minimizes hL hε p hp hk.1 hk.2 x hx
  rw [cell_functional_identity hN hε L p _ hk.1.monotone,
    cell_functional_identity hN hε L p x hx]
  exact sub_le_sub_right (div_le_div_of_nonneg_right hmin (Nat.cast_nonneg N)) _

theorem canonical_step_unique {N : ℕ} (hN : 0 < N) {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (p : Fin N → ℝ) (hp : Monotone p)
    (x : Fin N → ℝ) (hx : Monotone x)
    (heq : cellFunctional L ε p (step x) =
      cellFunctional L ε p (step (Spectral.auxiliaryRoots L ε hL hε p hp))) :
    x = Spectral.auxiliaryRoots L ε hL hε p hp := by
  have hk := Spectral.auxiliaryRoots_spec L ε hL hε p hp
  have hmin := ordered_bethe_zero_minimizes hL hε p hp hk.1 hk.2
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [cell_functional_identity hN hε L p x hx,
    cell_functional_identity hN hε L p _ hk.1.monotone] at heq
  have heDiv : finiteEnergy L ε p x / N =
      finiteEnergy L ε p (Spectral.auxiliaryRoots L ε hL hε p hp) / N := by linarith
  have he : finiteEnergy L ε p x = finiteEnergy L ε p
      (Spectral.auxiliaryRoots L ε hL hε p hp) :=
    (div_left_inj' hNr.ne').mp heDiv
  apply energy_minimizer_unique hL hε p hx hk.1.monotone _ hmin
  intro y hy
  rw [he]
  exact hmin y hy

/-- Unique minimization on the actual cell-constant domain, modulo equality
almost everywhere. Endpoint changes therefore introduce no false uniqueness. -/
theorem canonical_cell_minimizer {N : ℕ} (hN : 0 < N) {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (p : Fin N → ℝ) (hp : Monotone p) :
    CellMonotone N (step (Spectral.auxiliaryRoots L ε hL hε p hp)) ∧
      ∀ f : ℝ → ℝ, CellMonotone N f →
        cellFunctional L ε p (step (Spectral.auxiliaryRoots L ε hL hε p hp)) ≤
          cellFunctional L ε p f ∧
        (cellFunctional L ε p f =
          cellFunctional L ε p (step (Spectral.auxiliaryRoots L ε hL hε p hp)) →
            f =ᵐ[unitMeasure] step (Spectral.auxiliaryRoots L ε hL hε p hp)) := by
  have hk := Spectral.auxiliaryRoots_spec L ε hL hε p hp
  refine ⟨⟨_, hk.1.monotone, Filter.EventuallyEq.rfl⟩, ?_⟩
  intro f hf
  have hintegrable := CellMonotone.integrable_terms hN hε hf p
  obtain ⟨x, hx, hfx⟩ := hf
  have hF := cellFunctional_congr L ε p hfx
  constructor
  · rw [hF]
    exact canonical_step_minimizes hN hL hε p hp x hx
  · intro heq
    have hxk := canonical_step_unique hN hL hε p hp x hx (hF.symm.trans heq)
    simpa only [hxk] using hfx

end LiebLiniger.FixedPeriod.DiscreteVariational

namespace LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions

open CellAveragingCandidate DiscreteVariational

/-- The literal source functional with the actual physical quantum mass and
the same label/canonical-root cells used throughout the reconstruction. -/
def discreteFunctional (D : Actions) (ε : ℝ) (f : ℝ → ℝ) : ℝ :=
  D.L / 2 * (∫ t, (f t - step (D.labels ε) t) ^ 2 ∂unitMeasure) -
    D.quantumMass ε * (∫ t, ∫ s, ell ε |f t - f s| ∂unitMeasure ∂unitMeasure)

lemma discreteFunctional_eq_cellFunctional (D : Actions) (ε : ℝ) (f : ℝ → ℝ) :
    D.discreteFunctional ε f = cellFunctional D.L ε (D.labels ε) f := by
  unfold discreteFunctional cellFunctional
  rw [D.quantumMass_eq]

/-- The source open-interval formulation is exactly the same measure as the
common equal-cell representative, including for both interaction variables. -/
lemma discreteFunctional_source_formula (D : Actions) (ε : ℝ) (f : ℝ → ℝ) :
    D.discreteFunctional ε f =
      D.L / 2 * (∫ t : ℝ in Ioo (0 : ℝ) 1, (f t - step (D.labels ε) t) ^ 2) -
      D.quantumMass ε * (∫ t : ℝ in Ioo (0 : ℝ) 1,
        ∫ s : ℝ in Ioo (0 : ℝ) 1, ell ε |f t - f s|) := by
  simp only [discreteFunctional, source_unitMeasure_eq]

theorem discrete_functional_identity (D : Actions) {ε : ℝ} (hε : 0 < ε)
    (hN : 0 < D.count ε) (x : Fin (D.count ε) → ℝ) (hx : Monotone x) :
    D.discreteFunctional ε (step x) =
      finiteEnergy D.L ε (D.labels ε) x / D.count ε - ε * (Real.log ε - 1) := by
  rw [D.discreteFunctional_eq_cellFunctional]
  exact cell_functional_identity hN hε D.L (D.labels ε) x hx

theorem root_step_minimizes (D : Actions) {ε : ℝ} (hε : 0 < ε)
    (hN : 0 < D.count ε) :
    CellMonotone (D.count ε) (step (D.roots ε hε)) ∧
      ∀ f : ℝ → ℝ, CellMonotone (D.count ε) f →
        D.discreteFunctional ε (step (D.roots ε hε)) ≤ D.discreteFunctional ε f ∧
        (D.discreteFunctional ε f = D.discreteFunctional ε (step (D.roots ε hε)) →
          f =ᵐ[unitMeasure] step (D.roots ε hε)) := by
  simpa only [D.discreteFunctional_eq_cellFunctional, roots] using
    canonical_cell_minimizer hN D.period_pos hε (D.labels ε) (D.labels_monotone ε)

theorem rootQuantile_minimizes (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon) :
    CellMonotone (D.count ε.1) (D.rootQuantile hM ε) ∧
      ∀ f : ℝ → ℝ, CellMonotone (D.count ε.1) f →
        D.discreteFunctional ε.1 (D.rootQuantile hM ε) ≤ D.discreteFunctional ε.1 f ∧
        (D.discreteFunctional ε.1 f = D.discreteFunctional ε.1 (D.rootQuantile hM ε) →
          f =ᵐ[unitMeasure] D.rootQuantile hM ε) :=
  D.root_step_minimizes ε.2.1 (D.goodEpsilon_count_pos hM ε)

end LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
