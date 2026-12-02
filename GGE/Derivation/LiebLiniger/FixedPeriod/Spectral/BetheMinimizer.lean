import LiebLiniger.FixedPeriod.Spectral.FiniteEnergy
import LiebLiniger.FixedPeriod.Spectral.Localization
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-! The source finite-particle energy on the weak ordered chamber. -/
noncomputable section
namespace LiebLiniger.FixedPeriod
open Set Filter Spectral
open scoped Topology

/-- Exact source interaction sum: each ordered pair `a < b` occurs once. -/
def pairLogSum {N : ℕ} (ε : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), ell ε (x b - x a)

/-- The finite source energy, with the original factors `L/2` and `2ε`. -/
def finiteEnergy {N : ℕ} (L ε : ℝ) (p x : Fin N → ℝ) : ℝ :=
  L / 2 * ∑ a, (x a - p a) ^ 2 - 2 * ε * pairLogSum ε x

lemma monotone_interpolation {N : ℕ} {x y : Fin N → ℝ} (hx : Monotone x)
    (hy : Monotone y) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Monotone ((1 - t) • x + t • y) := by
  intro a b hab
  change (1 - t) * x a + t * y a ≤ (1 - t) * x b + t * y b
  exact add_le_add (mul_le_mul_of_nonneg_left (hx hab) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (hy hab) ht.1)

/-- Continuity extends to collision points in the weak chamber. -/
theorem finiteEnergy_continuousOn {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (L : ℝ) (p : Fin N → ℝ) :
    ContinuousOn (finiteEnergy L ε p) {x | Monotone x} := by
  have hi : ContinuousOn (pairLogSum ε) {x : Fin N → ℝ | Monotone x} := by
    apply continuousOn_finsetSum
    intro a ha
    apply continuousOn_finsetSum
    intro b hb
    apply (ell_continuousOn hε).comp
      ((continuous_apply b).sub (continuous_apply a)).continuousOn
    intro x hx
    exact sub_nonneg.mpr (hx (Finset.mem_filter.mp hb).2.le)
  have hq : Continuous (fun x : Fin N → ℝ => ∑ a, (x a - p a) ^ 2) := by
    apply continuous_finsetSum
    intro a ha
    exact ((continuous_apply a).sub continuous_const).pow 2
  exact (continuousOn_const.mul hq.continuousOn).sub (continuousOn_const.mul hi)

lemma quadratic_interpolation {N : ℕ} (p x y : Fin N → ℝ) (t : ℝ) :
    (∑ a, (((1 - t) • x + t • y) a - p a) ^ 2) =
      (1 - t) * ∑ a, (x a - p a) ^ 2 + t * ∑ a, (y a - p a) ^ 2 -
        t * (1 - t) * ∑ a, (x a - y a) ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma pairLogSum_concave_interpolation {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x y : Fin N → ℝ} (hx : Monotone x) (hy : Monotone y)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1 - t) * pairLogSum ε x + t * pairLogSum ε y ≤
      pairLogSum ε ((1 - t) • x + t • y) := by
  unfold pairLogSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  apply Finset.sum_le_sum
  intro b hb
  have hab := (Finset.mem_filter.mp hb).2.le
  have h := (ell_concaveOn hε).2 (sub_nonneg.mpr (hx hab))
    (sub_nonneg.mpr (hy hab)) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at h
  have hm : ((1 - t) • x + t • y) b - ((1 - t) • x + t • y) a =
      (1 - t) * (x b - x a) + t * (y b - y a) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hm]
  exact h

/-- The exact strong-convexity inequality from the source. -/
theorem finiteEnergy_strong_convex {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (L : ℝ) (p : Fin N → ℝ) {x y : Fin N → ℝ} (hx : Monotone x)
    (hy : Monotone y) {t : ℝ} (ht : t ∈ Icc 0 1) :
    finiteEnergy L ε p ((1 - t) • x + t • y) ≤
      (1 - t) * finiteEnergy L ε p x + t * finiteEnergy L ε p y -
        L / 2 * t * (1 - t) * ∑ a, (x a - y a) ^ 2 := by
  have hi := mul_le_mul_of_nonneg_left
    (pairLogSum_concave_interpolation hε hx hy ht) (by positivity : 0 ≤ 2 * ε)
  unfold finiteEnergy
  rw [quadratic_interpolation]
  nlinarith only [hi]

lemma finite_norm_sq_le_sum_sq {N : ℕ} (x : Fin N → ℝ) :
    ‖x‖ ^ 2 ≤ ∑ a, (x a) ^ 2 := by
  have hS : 0 ≤ ∑ a, (x a) ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg (x a))
  apply (Real.le_sqrt (norm_nonneg x) hS).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro a
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (fun b _ => sq_nonneg (x b)) (Finset.mem_univ a)

lemma quadratic_shift_lower_bound {N : ℕ} (p x : Fin N → ℝ) :
    ‖x‖ ^ 2 / 2 - ∑ a, (p a) ^ 2 ≤ ∑ a, (x a - p a) ^ 2 := by
  calc
    ‖x‖ ^ 2 / 2 - ∑ a, (p a) ^ 2 ≤
        (∑ a, (x a) ^ 2) / 2 - ∑ a, (p a) ^ 2 := by
      exact sub_le_sub_right
        (div_le_div_of_nonneg_right (finite_norm_sq_le_sum_sq x) (by norm_num)) _
    _ = ∑ a, ((x a) ^ 2 / 2 - (p a) ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_div]
    _ ≤ ∑ a, (x a - p a) ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      nlinarith [sq_nonneg (x a - 2 * p a)]

lemma pairLogSum_upper_bound {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : Fin N → ℝ} (hx : Monotone x) :
    pairLogSum ε x ≤ (N : ℝ) ^ 2 * (2 * ‖x‖ + ε) := by
  have hR : 0 ≤ 2 * ‖x‖ + ε := by positivity
  have hp (a b : Fin N) (hab : a < b) : ell ε (x b - x a) ≤ 2 * ‖x‖ + ε := by
    have ha : |x a| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x a
    have hb : |x b| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x b
    have hd : x b - x a ≤ 2 * ‖x‖ := by linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]
    calc
      ell ε (x b - x a) ≤ Real.log (x b - x a + ε) :=
        ell_le_log_add hε (sub_nonneg.mpr (hx hab.le))
      _ ≤ x b - x a + ε := Real.log_le_self (by linarith [hx hab.le])
      _ ≤ 2 * ‖x‖ + ε := add_le_add hd le_rfl
  unfold pairLogSum
  calc
    (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), ell ε (x b - x a)) ≤
        ∑ a : Fin N, ∑ b : Fin N, (2 * ‖x‖ + ε) := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        (∑ b ∈ Finset.univ.filter (fun b => a < b), ell ε (x b - x a)) ≤
            ∑ b ∈ Finset.univ.filter (fun b => a < b), (2 * ‖x‖ + ε) := by
          exact Finset.sum_le_sum (fun b hb => hp a b (Finset.mem_filter.mp hb).2)
        _ ≤ ∑ b : Fin N, (2 * ‖x‖ + ε) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => hR)
    _ = (N : ℝ) ^ 2 * (2 * ‖x‖ + ε) := by simp; ring

/-- An explicit quadratic lower bound, used to construct compact sublevels. -/
def energyLowerBound {N : ℕ} (L ε : ℝ) (p : Fin N → ℝ) (R : ℝ) : ℝ :=
  L / 4 * R ^ 2 - L / 2 * ∑ a, (p a) ^ 2 -
    2 * ε * (N : ℝ) ^ 2 * (2 * R + ε)

lemma energyLowerBound_le {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (p : Fin N → ℝ) {x : Fin N → ℝ} (hx : Monotone x) :
    energyLowerBound L ε p ‖x‖ ≤ finiteEnergy L ε p x := by
  have hq := mul_le_mul_of_nonneg_left (quadratic_shift_lower_bound p x)
    (by positivity : 0 ≤ L / 2)
  have hi := mul_le_mul_of_nonneg_left (pairLogSum_upper_bound hε hx)
    (by positivity : 0 ≤ 2 * ε)
  unfold energyLowerBound finiteEnergy
  nlinarith only [hq, hi]

lemma energyLowerBound_tendsto {N : ℕ} {L : ℝ} (hL : 0 < L) (ε : ℝ)
    (p : Fin N → ℝ) : Tendsto (energyLowerBound L ε p) atTop atTop := by
  have hl : Tendsto (fun R : ℝ => L / 4 * R - 4 * ε * (N : ℝ) ^ 2) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atTop_add_const_right atTop (-(4 * ε * (N : ℝ) ^ 2))
        (tendsto_id.const_mul_atTop (by positivity : 0 < L / 4))
  have hq := tendsto_id.atTop_mul_atTop₀ hl
  have h := tendsto_atTop_add_const_right atTop
    (-(L / 2 * ∑ a, (p a) ^ 2 + 2 * ε ^ 2 * (N : ℝ) ^ 2)) hq
  convert h using 1
  funext R
  unfold energyLowerBound
  simp only [id_eq]
  ring

/-- Coercivity holds within the exact closed ordered chamber. -/
theorem finiteEnergy_coercive {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (p : Fin N → ℝ) :
    Tendsto (finiteEnergy L ε p)
      (cocompact (Fin N → ℝ) ⊓ 𝓟 {x | Monotone x}) atTop := by
  have hn : Tendsto (fun x : Fin N → ℝ => ‖x‖)
      (cocompact (Fin N → ℝ) ⊓ 𝓟 {x | Monotone x}) atTop :=
    tendsto_norm_cocompact_atTop.mono_left inf_le_left
  apply tendsto_atTop_mono' _ ?_ ((energyLowerBound_tendsto hL ε p).comp hn)
  change ∀ᶠ x in cocompact (Fin N → ℝ) ⊓ 𝓟 {x | Monotone x},
    energyLowerBound L ε p ‖x‖ ≤ finiteEnergy L ε p x
  rw [eventually_inf_principal]
  exact Eventually.of_forall (fun x hx => energyLowerBound_le hL hε p hx)

/-- The closed weak chamber is nonempty and the finite source energy attains its infimum. -/
theorem exists_energy_minimizer {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (p : Fin N → ℝ) :
    ∃ x, Monotone x ∧ ∀ y, Monotone y → finiteEnergy L ε p x ≤ finiteEnergy L ε p y := by
  have h0 : Monotone (0 : Fin N → ℝ) := by intro a b hab; exact le_rfl
  obtain ⟨x, hx, hmin⟩ := (finiteEnergy_continuousOn hε L p).exists_isMinOn'
    isClosed_monotone h0
    ((finiteEnergy_coercive hL hε p).eventually
      (eventually_ge_atTop (finiteEnergy L ε p 0)))
  exact ⟨x, hx, fun y hy => hmin hy⟩

/-- Strong convexity excludes two different weakly ordered minimizers. -/
theorem energy_minimizer_unique {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (p : Fin N → ℝ) {x y : Fin N → ℝ} (hx : Monotone x) (hy : Monotone y)
    (hminx : ∀ z, Monotone z → finiteEnergy L ε p x ≤ finiteEnergy L ε p z)
    (hminy : ∀ z, Monotone z → finiteEnergy L ε p y ≤ finiteEnergy L ε p z) : x = y := by
  have heq : finiteEnergy L ε p x = finiteEnergy L ε p y :=
    le_antisymm (hminx y hy) (hminy x hx)
  have hm := monotone_interpolation hx hy (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  have hc := finiteEnergy_strong_convex hε L p hx hy
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  have hmin := hminx _ hm
  have hS : (∑ a, (x a - y a) ^ 2) = 0 := by
    have hnonneg : 0 ≤ ∑ a, (x a - y a) ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
    apply le_antisymm _ hnonneg
    by_contra hn
    have hpos : 0 < ∑ a, (x a - y a) ^ 2 := lt_of_not_ge hn
    have hp := mul_pos hL hpos
    rw [← heq] at hc
    nlinarith only [hc, hmin, hp]
  funext a
  have hi := Finset.single_le_sum (fun b _ => sq_nonneg (x b - y b)) (Finset.mem_univ a)
  rw [hS] at hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

/-- The exact finite-particle source energy has exactly one weakly ordered minimizer. -/
theorem exists_unique_energy_minimizer {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (p : Fin N → ℝ) :
    ∃! x, Monotone x ∧ ∀ y, Monotone y → finiteEnergy L ε p x ≤ finiteEnergy L ε p y := by
  obtain ⟨x, hx, hminx⟩ := exists_energy_minimizer hL hε p
  refine ⟨x, ⟨hx, hminx⟩, ?_⟩
  intro y hy
  exact energy_minimizer_unique hL hε p hy.1 hx hy.2 hminx

/-- The zero-based `Fin N` version of the source centered integer direction. -/
def centeredCollisionDirection {N : ℕ} (a : Fin N) : ℝ :=
  (a.val : ℝ) - ((N : ℝ) - 1) / 2

lemma sum_fin_indices (N : ℕ) :
    (∑ a : Fin N, (a.val : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma centeredCollisionDirection_sum (N : ℕ) :
    (∑ a : Fin N, centeredCollisionDirection a) = 0 := by
  unfold centeredCollisionDirection
  rw [Finset.sum_sub_distrib, sum_fin_indices]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma centeredCollisionDirection_strictMono (N : ℕ) :
    StrictMono (@centeredCollisionDirection N) := by
  intro a b hab
  unfold centeredCollisionDirection
  exact sub_lt_sub_right (by exact_mod_cast hab) _

/-- The source ordered-label covariance inequality; no positivity of labels is required. -/
theorem collision_quadratic_direction {N : ℕ} {p d : Fin N → ℝ} (hp : Monotone p)
    (hd0 : ∑ a, d a = 0) (hd : StrictMono d) : 0 ≤ ∑ a, p a * d a := by
  by_cases hN : N = 0
  · subst N
    simp
  · have h := (hp.monovary hd.monotone).sum_mul_sum_le_card_mul_sum
    rw [hd0, mul_zero, Fintype.card_fin] at h
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    exact nonneg_of_mul_nonneg_right h hNpos

/-- The quadratic first variation on a collision block, before its sign is used. -/
theorem collision_quadratic_hasDerivAt {N : ℕ} (L c : ℝ) (p d : Fin N → ℝ)
    (hd0 : ∑ a, d a = 0) :
    HasDerivAt (fun t : ℝ => L / 2 * ∑ a, (c + t * d a - p a) ^ 2)
      (-L * ∑ a, p a * d a) 0 := by
  have hd (a : Fin N) : HasDerivAt (fun t : ℝ => (c + t * d a - p a) ^ 2)
      (2 * (c - p a) * d a) 0 := by
    convert ((((hasDerivAt_id (0 : ℝ)).mul_const (d a)).const_add c).sub_const (p a)).pow 2 using 1
    · rfl
    · simp <;> ring
  have h := (HasDerivAt.fun_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin N))) => hd a)).const_mul (L / 2)
  convert h using 1
  have hs : (∑ a, 2 * (c - p a) * d a) =
      2 * c * (∑ a, d a) - 2 * ∑ a, p a * d a := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hs, hd0]
  ring

lemma collision_quadratic_derivative_nonpos {N : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {p d : Fin N → ℝ} (hp : Monotone p) (hd0 : ∑ a, d a = 0) (hd : StrictMono d) :
    -L * ∑ a, p a * d a ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (collision_quadratic_direction hp hd0 hd)

/-- The explicit derivative of the smooth kernel extension. -/
def ellSlope (ε r : ℝ) : ℝ := (Real.pi / 2 - Real.arctan (r / ε)) / ε

lemma ellSlope_pos {ε : ℝ} (hε : 0 < ε) (r : ℝ) : 0 < ellSlope ε r :=
  div_pos (sub_pos.mpr (Real.arctan_lt_pi_div_two _)) hε

/-- A differentiable algebraic extension, used only to vary ordered points. -/
def smoothFiniteEnergy {N : ℕ} (L ε : ℝ) (p x : Fin N → ℝ) : ℝ :=
  L / 2 * ∑ a, (x a - p a) ^ 2 -
    2 * ε * ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), ellSmooth ε (x b - x a)

lemma finiteEnergy_eq_smooth {N : ℕ} {ε : ℝ} (hε : 0 < ε) (L : ℝ)
    (p : Fin N → ℝ) {x : Fin N → ℝ} (hx : Monotone x) :
    finiteEnergy L ε p x = smoothFiniteEnergy L ε p x := by
  unfold finiteEnergy pairLogSum smoothFiniteEnergy
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  exact ell_eq_ellSmooth hε (sub_nonneg.mpr (hx (Finset.mem_filter.mp hb).2.le))

/-- The gradient of the smooth extension, retaining separate lower/upper index sums. -/
def smoothEnergyGradient {N : ℕ} (L ε : ℝ) (p x : Fin N → ℝ) (a : Fin N) : ℝ :=
  L * (x a - p a) - 2 * ε *
    ((∑ b ∈ Finset.univ.filter (fun b => b < a), ellSlope ε (x a - x b)) -
      ∑ b ∈ Finset.univ.filter (fun b => a < b), ellSlope ε (x b - x a))

lemma sum_ordered_pair_sub {N : ℕ} (K : Fin N → Fin N → ℝ) (d : Fin N → ℝ) :
    (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), K a b * (d b - d a)) =
      ∑ a, d a * ((∑ b ∈ Finset.univ.filter (fun b => b < a), K b a) -
        ∑ b ∈ Finset.univ.filter (fun b => a < b), K a b) := by
  have hfirst : (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), K a b * d b) =
      ∑ b, d b * ∑ a ∈ Finset.univ.filter (fun a => a < b), K a b := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    split_ifs <;> ring
  have hsecond : (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), K a b * d a) =
      ∑ a, d a * ∑ b ∈ Finset.univ.filter (fun b => a < b), K a b := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hfirst, hsecond]

/-- The exact first variation of the smooth extension in an arbitrary real direction. -/
theorem smoothFiniteEnergy_hasDerivAt {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (L : ℝ) (p x d : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => smoothFiniteEnergy L ε p (x + t • d))
      (∑ a, smoothEnergyGradient L ε p x a * d a) 0 := by
  have hq (a : Fin N) : HasDerivAt (fun t : ℝ => (x a + t * d a - p a) ^ 2)
      (2 * (x a - p a) * d a) 0 := by
    convert ((((hasDerivAt_id (0 : ℝ)).mul_const (d a)).const_add (x a)).sub_const (p a)).pow 2 using 1
    · rfl
    · simp <;> ring
  have hi (a b : Fin N) :
      HasDerivAt (fun t : ℝ => ellSmooth ε ((x b + t * d b) - (x a + t * d a)))
        (ellSlope ε (x b - x a) * (d b - d a)) 0 := by
    have hg : HasDerivAt (fun t : ℝ => (x b + t * d b) - (x a + t * d a))
        (d b - d a) 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).mul_const (d b)).const_add (x b)).sub
        (((hasDerivAt_id (0 : ℝ)).mul_const (d a)).const_add (x a)) using 1
      · rfl
      · simp
    exact (ellSmooth_hasDerivAt hε (x b - x a)).comp_of_eq 0 hg (by simp)
  have hqsum := (HasDerivAt.fun_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin N))) => hq a)).const_mul (L / 2)
  have hisum := (HasDerivAt.fun_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin N))) =>
    HasDerivAt.fun_sum (fun b (_ : b ∈ Finset.univ.filter (fun b => a < b)) => hi a b))).const_mul (2 * ε)
  have h := hqsum.sub hisum
  convert h using 1
  · rfl
  · have hqeq : L / 2 * (∑ a, 2 * (x a - p a) * d a) =
        ∑ a, L * (x a - p a) * d a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    rw [hqeq, sum_ordered_pair_sub]
    unfold smoothEnergyGradient
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring

/-- Equal coordinates have strictly separated gradient components for ordered labels. -/
theorem smoothEnergyGradient_collision_lt {N : ℕ} {L ε : ℝ} (hL : 0 ≤ L)
    (hε : 0 < ε) {p x : Fin N → ℝ} (hp : Monotone p) {i j : Fin N}
    (hij : i < j) (hxij : x i = x j) :
    smoothEnergyGradient L ε p x j < smoothEnergyGradient L ε p x i := by
  let A := Finset.univ.filter (fun b : Fin N => b < i)
  let B := Finset.univ.filter (fun b : Fin N => b < j)
  let C := Finset.univ.filter (fun b : Fin N => j < b)
  let D := Finset.univ.filter (fun b : Fin N => i < b)
  have hAB : insert i A ⊆ B := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hij
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hb.trans hij
  have hCD : insert j C ⊆ D := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hij
    · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hij.trans hb
  have hl := Finset.sum_le_sum_of_subset_of_nonneg hAB
    (fun b _ _ => (ellSlope_pos hε (x i - x b)).le)
  have hr := Finset.sum_le_sum_of_subset_of_nonneg hCD
    (fun b _ _ => (ellSlope_pos hε (x b - x i)).le)
  rw [Finset.sum_insert (by simp [A]), sub_self] at hl
  rw [Finset.sum_insert (by simp [C]), ← hxij, sub_self] at hr
  have hqp := mul_le_mul_of_nonneg_left (sub_le_sub_left (hp hij.le) (x i)) hL
  have hpos := mul_pos hε (ellSlope_pos hε 0)
  unfold smoothEnergyGradient
  rw [← hxij]
  change ellSlope ε 0 + (∑ b ∈ A, ellSlope ε (x i - x b)) ≤
    ∑ b ∈ B, ellSlope ε (x i - x b) at hl
  change ellSlope ε 0 + (∑ b ∈ C, ellSlope ε (x b - x i)) ≤
    ∑ b ∈ D, ellSlope ε (x b - x i) at hr
  have hl2 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * ε)
  have hr2 := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * ε)
  dsimp only [A, B, C, D] at hl2 hr2
  nlinarith only [hl2, hr2, hqp, hpos]

/-- A direction ordered within each collision block preserves the weak chamber locally. -/
theorem eventually_monotone_perturbation {N : ℕ} {x d : Fin N → ℝ} (hx : Monotone x)
    (hd : ∀ a b, a ≤ b → x a = x b → d a ≤ d b) :
    ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0, Monotone (x + t • d) := by
  have hp (a b : Fin N) :
      ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0, a ≤ b → (x + t • d) a ≤ (x + t • d) b := by
    by_cases hab : a ≤ b
    · by_cases heq : x a = x b
      · filter_upwards [self_mem_nhdsWithin] with t ht
        intro _
        change x a + t * d a ≤ x b + t * d b
        have hmul := mul_le_mul_of_nonneg_left (hd a b hab heq) ht
        linarith only [hmul, heq]
      · have hlt : x a < x b := lt_of_le_of_ne (hx hab) heq
        have hc : ContinuousAt (fun t : ℝ => (x b + t * d b) - (x a + t * d a)) 0 := by fun_prop
        have hpos : ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0,
            0 < (x b + t * d b) - (x a + t * d a) := by
          apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
          have hzero : 0 < (x b + (0 : ℝ) * d b) - (x a + 0 * d a) := by
            simpa only [zero_mul, add_zero] using sub_pos.mpr hlt
          exact hc.eventually (isOpen_Ioi.mem_nhds hzero)
        filter_upwards [hpos] with t ht
        intro _
        exact sub_nonneg.mp ht.le
    · exact Eventually.of_forall (fun t h => False.elim (hab h))
  filter_upwards [eventually_all.2 (fun a => eventually_all.2 (fun b => hp a b))] with t ht
  exact fun a b hab => ht a b hab

/-- The endpoint direction of a collision block. It has zero sum and opens some internal gaps. -/
def collisionEndpointDirection {N : ℕ} (i j a : Fin N) : ℝ :=
  (if a = j then 1 else 0) - (if a = i then 1 else 0)

lemma collisionEndpointDirection_dot {N : ℕ} (g : Fin N → ℝ) (i j : Fin N) :
    (∑ a, g a * collisionEndpointDirection i j a) = g j - g i := by
  unfold collisionEndpointDirection
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp

lemma collisionEndpointDirection_monotoneOn {N : ℕ} {i j : Fin N} (hij : i < j) :
    MonotoneOn (collisionEndpointDirection i j) (Set.Icc i j) := by
  intro a ha b hb hab
  change i ≤ a ∧ a ≤ j at ha
  change i ≤ b ∧ b ≤ j at hb
  unfold collisionEndpointDirection
  split_ifs <;> norm_num <;> omega

/-- A negative one-sided first variation contradicts chamber minimality. -/
lemma not_minimizer_of_negative_variation {N : ℕ} (L ε : ℝ) (p x d : Fin N → ℝ)
    {D : ℝ} (hD : D < 0)
    (hd : HasDerivWithinAt (fun t : ℝ => finiteEnergy L ε p (x + t • d)) D (Set.Ici 0) 0)
    (hch : ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0, Monotone (x + t • d))
    (hmin : ∀ y, Monotone y → finiteEnergy L ε p x ≤ finiteEnergy L ε p y) : False := by
  have hf := hd.liminf_right_slope_le hD
  have hch' := hch.filter_mono (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, htneg, htpos, htch⟩ :=
    (hf.and_eventually (hpos.and hch')).exists
  have hm := hmin _ htch
  have hnonneg : 0 ≤ slope (fun s : ℝ => finiteEnergy L ε p (x + s • d)) 0 t := by
    rw [slope_def_field]
    simp only [zero_smul, add_zero, sub_zero]
    exact div_nonneg (sub_nonneg.mpr hm) htpos.le
  exact (not_lt_of_ge hnonneg) htneg

/-- The minimizer has no collisions. The source collision-block variation is realized by
moving its first endpoint left and its last endpoint right; the intermediate coordinates
stay fixed. This direction has zero sum and gives the same strict first-order contradiction. -/
theorem minimizer_strictMono {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    {p x : Fin N → ℝ} (hp : Monotone p) (hx : Monotone x)
    (hmin : ∀ y, Monotone y → finiteEnergy L ε p x ≤ finiteEnergy L ε p y) : StrictMono x := by
  classical
  by_contra hstrict
  have hc : ∃ a b, a < b ∧ x a = x b := by
    by_contra hn
    push_neg at hn
    apply hstrict
    intro a b hab
    exact lt_of_le_of_ne (hx hab.le) (hn a b hab)
  obtain ⟨a, b, hab, heq⟩ := hc
  let S : Finset (Fin N) := Finset.univ.filter (fun k => x k = x a)
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S, heq]
  have hS : S.Nonempty := ⟨a, ha⟩
  let i := S.min' hS
  let j := S.max' hS
  have hi : i ∈ S := Finset.min'_mem S hS
  have hj : j ∈ S := Finset.max'_mem S hS
  have hic : x i = x a := (Finset.mem_filter.mp hi).2
  have hjc : x j = x a := (Finset.mem_filter.mp hj).2
  have hij : i < j := lt_of_le_of_lt (Finset.min'_le S a ha)
    (lt_of_lt_of_le hab (Finset.le_max' S b hb))
  let d := collisionEndpointDirection i j
  have hd : ∀ k l, k ≤ l → x k = x l → d k ≤ d l := by
    intro k l hkl hxeq
    by_cases hkc : x k = x a
    · have hlc : x l = x a := hxeq.symm.trans hkc
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkc⟩
      have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlc⟩
      exact collisionEndpointDirection_monotoneOn hij
        ⟨Finset.min'_le S k hkS, Finset.le_max' S k hkS⟩
        ⟨Finset.min'_le S l hlS, Finset.le_max' S l hlS⟩ hkl
    · have hlc : x l ≠ x a := fun h => hkc (hxeq.trans h)
      have hki : k ≠ i := fun h => hkc ((congrArg x h).trans hic)
      have hkj : k ≠ j := fun h => hkc ((congrArg x h).trans hjc)
      have hli : l ≠ i := fun h => hlc ((congrArg x h).trans hic)
      have hlj : l ≠ j := fun h => hlc ((congrArg x h).trans hjc)
      simp [d, collisionEndpointDirection, hki, hkj, hli, hlj]
  have hch := eventually_monotone_perturbation hx hd
  have hder : HasDerivWithinAt (fun t : ℝ => finiteEnergy L ε p (x + t • d))
      (smoothEnergyGradient L ε p x j - smoothEnergyGradient L ε p x i) (Set.Ici 0) 0 := by
    have h := (smoothFiniteEnergy_hasDerivAt hε L p x d).hasDerivWithinAt (s := Set.Ici (0 : ℝ))
    rw [collisionEndpointDirection_dot] at h
    apply h.congr_of_eventuallyEq
    · filter_upwards [hch] with t ht
      exact finiteEnergy_eq_smooth hε L p ht
    · simpa using finiteEnergy_eq_smooth hε L p hx
  exact not_minimizer_of_negative_variation L ε p x d
    (sub_neg.mpr (smoothEnergyGradient_collision_lt hL.le hε hp hij (hic.trans hjc.symm)))
    hder hch hmin

lemma eps_mul_ellSlope {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ε * ellSlope ε r = Real.arctan (ε / r) := by
  have ha : Real.arctan (ε / r) = Real.pi / 2 - Real.arctan (r / ε) := by
    simpa only [inv_div] using Real.arctan_inv_of_pos (div_pos hr hε)
  rw [ha]
  unfold ellSlope
  field_simp [hε.ne']

/-- At strict chamber points, the source gradient is exactly its Bethe residual. -/
theorem smoothEnergyGradient_eq_residual {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (L : ℝ) (p : Fin N → ℝ) {x : Fin N → ℝ} (hx : StrictMono x) (a : Fin N) :
    smoothEnergyGradient L ε p x a = betheResidual L ε p x a := by
  let A := Finset.univ.filter (fun b : Fin N => b < a)
  let B := Finset.univ.filter (fun b : Fin N => a < b)
  have hsplit : Finset.univ.erase a = A ∪ B := by
    ext b
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, A, B,
      Finset.mem_union, Finset.mem_filter, true_and]
    exact ne_iff_lt_or_gt
  have hdisjoint : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro b hbA hbB
    exact (Finset.mem_filter.mp hbA).2.asymm (Finset.mem_filter.mp hbB).2
  have hleft : (∑ b ∈ A, Real.arctan (ε / (x a - x b))) =
      ε * ∑ b ∈ A, ellSlope ε (x a - x b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    exact (eps_mul_ellSlope hε (sub_pos.mpr (hx (Finset.mem_filter.mp hb).2))).symm
  have hright : (∑ b ∈ B, Real.arctan (ε / (x a - x b))) =
      -ε * ∑ b ∈ B, ellSlope ε (x b - x a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [show x a - x b = -(x b - x a) by ring, div_neg, Real.arctan_neg,
      ← eps_mul_ellSlope hε (sub_pos.mpr (hx (Finset.mem_filter.mp hb).2))]
    ring
  unfold smoothEnergyGradient betheResidual
  rw [hsplit, Finset.sum_union hdisjoint, hleft, hright]
  ring

lemma eventually_strictMono_perturbation {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x)
    (d : Fin N → ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), StrictMono (x + t • d) := by
  have hp (a b : Fin N) : ∀ᶠ t in 𝓝 (0 : ℝ), a < b → (x + t • d) a < (x + t • d) b := by
    by_cases hab : a < b
    · have hc : ContinuousAt (fun t : ℝ => (x b + t * d b) - (x a + t * d a)) 0 := by fun_prop
      have hzero : 0 < (x b + (0 : ℝ) * d b) - (x a + 0 * d a) := by
        simpa only [zero_mul, add_zero] using sub_pos.mpr (hx hab)
      have he : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (x b + t * d b) - (x a + t * d a) :=
        hc.eventually (isOpen_Ioi.mem_nhds hzero)
      filter_upwards [he] with t ht
      intro _
      exact sub_pos.mp ht
    · exact Eventually.of_forall (fun t h => False.elim (hab h))
  filter_upwards [eventually_all.2 (fun a => eventually_all.2 (fun b => hp a b))] with t ht
  exact fun a b hab => ht a b hab

/-- Interior minimizers satisfy every source Bethe equation. -/
theorem strict_minimizer_residual_zero {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (L : ℝ) (p : Fin N → ℝ) {x : Fin N → ℝ} (hx : StrictMono x)
    (hmin : ∀ y, Monotone y → finiteEnergy L ε p x ≤ finiteEnergy L ε p y) :
    ∀ a, betheResidual L ε p x a = 0 := by
  intro a
  let d : Fin N → ℝ := fun b => if b = a then 1 else 0
  have hch := eventually_strictMono_perturbation hx d
  have hd : HasDerivAt (fun t : ℝ => finiteEnergy L ε p (x + t • d))
      (betheResidual L ε p x a) 0 := by
    have h := smoothFiniteEnergy_hasDerivAt hε L p x d
    have hsum : (∑ b, smoothEnergyGradient L ε p x b * d b) = betheResidual L ε p x a := by
      simp only [d, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact smoothEnergyGradient_eq_residual hε L p hx a
    rw [hsum] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hch] with t ht
    exact finiteEnergy_eq_smooth hε L p ht.monotone
  have hm : IsLocalMin (fun t : ℝ => finiteEnergy L ε p (x + t • d)) 0 := by
    filter_upwards [hch] with t ht
    simpa only [zero_smul, add_zero] using hmin (x + t • d) ht.monotone
  exact hm.hasDerivAt_eq_zero hd

/-- Source existence and uniqueness for arbitrary nondecreasing real labels. -/
theorem auxiliary_bethe_exists_unique {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (p : Fin N → ℝ) (hp : Monotone p) :
    ∃! x, StrictMono x ∧ ∀ a, betheResidual L ε p x a = 0 := by
  obtain ⟨x, hx, hmin⟩ := exists_energy_minimizer hL hε p
  have hs := minimizer_strictMono hL hε hp hx hmin
  have hz := strict_minimizer_residual_zero hε L p hs hmin
  refine ⟨x, ⟨hs, hz⟩, ?_⟩
  intro y hy
  exact ordered_solution_unique hL hε p y x hy.1 hs hy.2 hz

/-- Every strictly ordered Bethe zero is the source energy minimizer. -/
theorem ordered_bethe_zero_minimizes {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (p : Fin N → ℝ) (hp : Monotone p) {x : Fin N → ℝ} (hx : StrictMono x)
    (hz : ∀ a, betheResidual L ε p x a = 0) :
    ∀ y, Monotone y → finiteEnergy L ε p x ≤ finiteEnergy L ε p y := by
  obtain ⟨z, hzm, hmin⟩ := exists_energy_minimizer hL hε p
  have hzs := minimizer_strictMono hL hε hp hzm hmin
  have hzero := strict_minimizer_residual_zero hε L p hzs hmin
  have heq := ordered_solution_unique hL hε p x z hx hzs hz hzero
  simpa only [heq] using hmin

end LiebLiniger.FixedPeriod
