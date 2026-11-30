import NlsGge.Hierarchy.Positive.Densities
import NlsGge.InfiniteVolume.Hierarchy.Generators

/-!
# IN-HIERARCHY-GENERATOR clause (1), step V1: from the positive density to the Riccati integrand

On a bounded interval `(a,b)` and for a variation `φ` supported in `(a,b)`, the local charge
`∫_a^b ρ_{2j}(u + εφ)` differs from `∫_a^b Re((-1)^{j+1} (u+εφ) p_{2j+1}(u+εφ))` by a constant
independent of `ε`.  This is the charge normalization `Q_{2j} = (-1)^{j+1} ∫ q p_{2j+1}` used by the

is taken from its proved source `NlsGge.Hierarchy.Positive.jacobi_charge_identity` (IN-JACOBI,
line clause, compactly supported smooth fields), which is also the input of
`periodCharge_eq_riccati` used by `NlsGge.Signed.Periodic.positive_charge_spectral_trace`.
Reduction to compact support: smooth cutoff equal to `1` on `(a,b)` plus germ locality of both
densities.  No hypothesis is added.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

open NlsGge.Hierarchy.Positive

/-- the varied field `u + ε φ` -/
def vary (u φ : ℝ → ℂ) (ε : ℝ) : ℝ → ℂ := fun x => u x + (ε : ℂ) * φ x

/-- real part of the Riccati charge integrand `(-1)^{j+1} u p_{2j+1}(u)` -/
def riccatiDensity (j : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℝ :=
  ((-1 : ℂ) ^ (j + 1) * (f x * riccatiCoefficient f (2 * j + 1) x)).re

theorem riccati_integrand_eq_seed {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (j : ℕ) (x : ℝ) :
    (-1 : ℂ) ^ (j + 1) * (g x * riccatiCoefficient g (2 * j + 1) x) =
      g x * conj (seedIterate g (2 * j) 0 x) := by
  have h := congrFun ((formal_resolvent_identity g hg).2.2.2.2.2.2 (2 * j)) x
  rw [show seedIterate g (2 * j) 0 x = resolventCoefficient g (2 * j + 1) x from h]
  simp only [resolventCoefficient, Nat.add_sub_cancel, map_mul, map_neg, map_pow,
    Complex.conj_conj, pow_mul, Complex.I_sq, map_one]
  ring

theorem density_eq_sum_seed (g : ℝ → ℂ) (j : ℕ) :
    density j g = fun x => ∑ k ∈ Finset.range (j + 1), ‖seedIterate g j k x‖ ^ 2 := by
  funext x
  rw [density_eq_pointwiseSqNorm, pointwiseSqNorm_eq_sum (N := j + 1)
    (fun k hk => iterate_zeroBasedSeed_support g j k (by omega))]

theorem continuous_density {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (j : ℕ) : Continuous (density j g) := by
  rw [density_eq_sum_seed]
  exact continuous_finsetSum _ fun k _ => (contDiff_seedIterate hg j k).continuous.norm.pow 2

theorem integrable_density {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (j : ℕ) :
    Integrable (density j g) := by
  rw [density_eq_sum_seed]
  refine integrable_finsetSum _ fun k _ => ?_
  exact ((contDiff_seedIterate hg j k).continuous.norm.pow 2).integrable_of_hasCompactSupport
    ((hasCompactSupport_seedIterate hc j k).mono fun x hx h0 => hx (by simp [h0]))

theorem riccatiDensity_eq_seed {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    riccatiDensity j g = fun x => (g x * conj (seedIterate g (2 * j) 0 x)).re := by
  funext x
  rw [riccatiDensity, riccati_integrand_eq_seed hg]

theorem continuous_riccati_integrand {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    Continuous (fun x => g x * conj (seedIterate g (2 * j) 0 x)) :=
  hg.continuous.mul (Complex.continuous_conj.comp (contDiff_seedIterate hg (2 * j) 0).continuous)

theorem continuous_riccatiDensity {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    Continuous (riccatiDensity j g) := by
  rw [riccatiDensity_eq_seed hg]
  exact Complex.continuous_re.comp (continuous_riccati_integrand hg j)

theorem integrable_riccati_integrand {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (j : ℕ) : Integrable (fun x => (-1 : ℂ) ^ (j + 1) * (g x * riccatiCoefficient g (2 * j + 1) x)) := by
  have : (fun x => (-1 : ℂ) ^ (j + 1) * (g x * riccatiCoefficient g (2 * j + 1) x)) =
      fun x => g x * conj (seedIterate g (2 * j) 0 x) := funext (riccati_integrand_eq_seed hg j)
  rw [this]
  exact (continuous_riccati_integrand hg j).integrable_of_hasCompactSupport
    (hc.mono fun x hx h0 => hx (by simp [h0]))

theorem riccatiDensity_local {f g : ℝ → ℂ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) (j : ℕ) :
    riccatiDensity j f x = riccatiDensity j g x := by
  unfold riccatiDensity
  rw [h.eq_of_nhds, riccatiCoefficient_eq_of_eventuallyEq h]

/-- Line identity (IN-JACOBI, line clause): for a compactly supported smooth field the integrals of
the positive density and of the Riccati integrand agree. -/
theorem line_density_eq_riccati {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (j : ℕ) : ∫ x, density j g x = ∫ x, riccatiDensity j g x := by
  obtain ⟨h1, h2, _⟩ := jacobi_charge_identity.2 j g hg hc
  have hD : ∫ x, density j g x = ∫ x, pointwiseSqNorm (seedIterate g j) x := by
    simp_rw [density_eq_pointwiseSqNorm]
  rw [hD]
  have h3 := congrArg Complex.re (h1.trans h2)
  rw [Complex.ofReal_re, ← integral_const_mul] at h3
  rw [← h3]
  have h4 := integral_re (integrable_riccati_integrand hg hc j)
  simpa [riccatiDensity] using h4.symm

/-- generic localization: an `ε`-variation supported in `(a,b)` of a germ-local density. -/
theorem interval_eq_line_sub (F : (ℝ → ℂ) → ℝ → ℝ)
    (hloc : ∀ (f g : ℝ → ℂ) (x : ℝ), f =ᶠ[𝓝 x] g → F f x = F g x)
    {u φ χ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hφ : tsupport φ ⊆ Set.Ioo a b)
    (hχ : ∀ x ∈ Set.Ioo a b, χ x = 1)
    (hint : ∀ ε : ℝ, Integrable (F (fun x => χ x * vary u φ ε x)))
    (hii : ∀ ε : ℝ, IntervalIntegrable (F (vary u φ ε)) volume a b) (ε : ℝ) :
    ∫ x in a..b, F (vary u φ ε) x =
      (∫ x, F (fun y => χ y * vary u φ ε y) x) - (∫ x, F (fun y => χ y * vary u φ 0 y) x)
        + ∫ x in a..b, F (vary u φ 0) x := by
  have hpt : ∀ x, F (fun y => χ y * vary u φ ε y) x - F (fun y => χ y * vary u φ 0 y) x =
      (Set.Ioc a b).indicator (fun x => F (vary u φ ε) x - F (vary u φ 0) x) x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hxI := hφ hx
      have hev : ∀ᶠ y in 𝓝 x, χ y = 1 := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxI) hχ
      rw [Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hxI)]
      have e1 : (fun y => χ y * vary u φ ε y) =ᶠ[𝓝 x] vary u φ ε :=
        hev.mono fun y hy => by simp only [hy, one_mul]
      have e0 : (fun y => χ y * vary u φ 0 y) =ᶠ[𝓝 x] vary u φ 0 :=
        hev.mono fun y hy => by simp only [hy, one_mul]
      rw [hloc _ _ x e1, hloc _ _ x e0]
    · have hev : ∀ᶠ y in 𝓝 x, φ y = 0 := by
        have hn : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hx
        refine Filter.mem_of_superset hn fun y hy => ?_
        by_contra h
        exact hy (subset_tsupport φ (Function.mem_support.mpr h))
      have h1 : vary u φ ε =ᶠ[𝓝 x] vary u φ 0 := hev.mono fun y hy => by simp [vary, hy]
      have h2 : (fun y => χ y * vary u φ ε y) =ᶠ[𝓝 x] (fun y => χ y * vary u φ 0 y) :=
        h1.mono fun y hy => by simp only [hy]
      rw [hloc _ _ x h2, sub_self, Set.indicator_apply]
      split_ifs
      · rw [hloc _ _ x h1, sub_self]
      · rfl
  have hL : ∫ x, (F (fun y => χ y * vary u φ ε y) x - F (fun y => χ y * vary u φ 0 y) x) =
      ∫ x in a..b, (F (vary u φ ε) x - F (vary u φ 0) x) := by
    simp_rw [hpt]
    rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab]
  rw [integral_sub (hint ε) (hint 0), intervalIntegral.integral_sub (hii ε) (hii 0)] at hL
  linarith

/-- V1: the local positive charge and the local Riccati charge differ by an `ε`-independent constant. -/
theorem localCharge_eq_riccati_add_const (j : ℕ) {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hφs : ContDiff ℝ ∞ φ) {a b : ℝ} (hab : a < b) (hφ : tsupport φ ⊆ Set.Ioo a b) :
    ∃ c : ℝ, ∀ ε : ℝ, ∫ x in a..b, density j (vary u φ ε) x =
      (∫ x in a..b, riccatiDensity j (vary u φ ε) x) + c := by
  let β : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2, (b - a) / 2 + 1, by linarith, by linarith⟩
  let χ : ℝ → ℂ := fun x => ((β x : ℝ) : ℂ)
  have hχs : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hχc : HasCompactSupport χ := β.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχ : ∀ x ∈ Set.Ioo a b, χ x = 1 := by
    intro x hx
    have hm : x ∈ Metric.closedBall ((a + b) / 2) β.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      show -((b - a) / 2) ≤ x - (a + b) / 2 ∧ x - (a + b) / 2 ≤ (b - a) / 2
      constructor <;> linarith [hx.1, hx.2]
    simp [χ, β.one_of_mem_closedBall hm]
  have hvs : ∀ ε : ℝ, ContDiff ℝ ∞ (vary u φ ε) := fun ε => hu.add (contDiff_const.mul hφs)
  have hws : ∀ ε : ℝ, ContDiff ℝ ∞ (fun x => χ x * vary u φ ε x) := fun ε => hχs.mul (hvs ε)
  have hwc : ∀ ε : ℝ, HasCompactSupport (fun x => χ x * vary u φ ε x) := fun ε => hχc.mul_right
  have E1 := interval_eq_line_sub (density j) (fun f g x h => density_eq_of_eventuallyEq h j)
    hab.le hφ hχ (fun ε => integrable_density (hws ε) (hwc ε) j)
    (fun ε => (continuous_density (hvs ε) j).intervalIntegrable _ _)
  have E2 := interval_eq_line_sub (riccatiDensity j) (fun f g x h => riccatiDensity_local h j)
    hab.le hφ hχ (fun ε => (continuous_riccatiDensity (hws ε) j).integrable_of_hasCompactSupport
      ((hwc ε).mono fun x hx h0 => hx (by
        rw [riccatiDensity_eq_seed (hws ε)]; simp only [h0, zero_mul, Complex.zero_re])))
    (fun ε => (continuous_riccatiDensity (hvs ε) j).intervalIntegrable _ _)
  refine ⟨(∫ x in a..b, density j (vary u φ 0) x) - ∫ x in a..b, riccatiDensity j (vary u φ 0) x,
    fun ε => ?_⟩
  rw [E1 ε, E2 ε, line_density_eq_riccati (hws ε) (hwc ε), line_density_eq_riccati (hws 0) (hwc 0)]
  ring

end NlsGge.InfiniteVolume.Hierarchy
