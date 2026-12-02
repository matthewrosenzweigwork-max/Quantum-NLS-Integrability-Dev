import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Spectral.GGEWeights
import LiebLiniger.FixedPeriod.Spectral.OccupationConfiguration

/-!
Finite-root estimates for S4-007--011. The roots below are the canonical
solutions of the literal Bethe equations. The only scalar comparison inputs
are upper bounds on the actual finite mass and second label moment; the
occupation carrier supplies those bounds from its floor occupations.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Spectral

open NlsGge NlsGge.Weights
open scoped BigOperators

variable {c : ℕ → ℝ}

def logWeightConstant (b : CoefficientBounds c) : ℝ :=
  2 * (2 * (b.upper / b.lower) ^ (1 / 4 : ℝ))

lemma logWeightConstant_pos (b : CoefficientBounds c) : 0 < logWeightConstant b := by
  dsimp [logWeightConstant]
  exact mul_pos (by norm_num) (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos
      (div_pos (b.lower_pos.trans_le b.lower_le_upper) b.lower_pos) _))

def rootGlobalConstant (b : CoefficientBounds c) (L : ℝ) : ℝ :=
  logWeightConstant b * Real.sqrt 2 / Real.sqrt (Real.sqrt L)

lemma rootGlobalConstant_pos (b : CoefficientBounds c) {L : ℝ} (hL : 0 < L) :
    0 < rootGlobalConstant b L := by
  exact div_pos (mul_pos (logWeightConstant_pos b) (Real.sqrt_pos.mpr (by norm_num)))
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL))

lemma sqrt_sqrt_eq_quarter {M : ℝ} (hM : 0 ≤ M) :
    Real.sqrt (Real.sqrt M) = M ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hM]
  norm_num

/-- S4-007 for actual canonical roots. Here M is any upper bound on the
actual finite mass εN, so the physical mass bound can be inserted directly. -/
theorem root_log_weight_global_of_mass_bound (b : CoefficientBounds c)
    {N : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (labels : Fin N → ℝ) (hp : Monotone labels) (M : ℝ)
    (hmass : ε * N ≤ M) (i : Fin N) :
    |Real.log (weight c (auxiliaryRoots L ε hL hε labels hp i)) -
      Real.log (weight c (labels i))| ≤
        rootGlobalConstant b L * M ^ (1 / 4 : ℝ) := by
  have hM : 0 ≤ M := (mul_nonneg hε.le (Nat.cast_nonneg N)).trans hmass
  have hdisp := (auxiliary_root_localization L ε hL hε labels hp).1 i
  have hdispM : |auxiliaryRoots L ε hL hε labels hp i - labels i| ≤
      2 * Real.sqrt (M / L) := hdisp.trans
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right hmass hL.le))) (by norm_num))
  calc
    |Real.log (weight c (auxiliaryRoots L ε hL hε labels hp i)) -
        Real.log (weight c (labels i))| ≤
        logWeightConstant b * Real.sqrt
          |auxiliaryRoots L ε hL hε labels hp i - labels i| :=
      log_weight_holder b _ _
    _ ≤ logWeightConstant b * Real.sqrt (2 * Real.sqrt (M / L)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdispM)
        (logWeightConstant_pos b).le
    _ = rootGlobalConstant b L * M ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div hM,
        Real.sqrt_div (Real.sqrt_nonneg M), sqrt_sqrt_eq_quarter hM]
      dsimp [rootGlobalConstant]
      ring

def rootLocalConstant (b : CoefficientBounds c) (L : ℝ) : ℝ :=
  logWeightConstant b * (8 / L + 4 / Real.sqrt L)

lemma rootLocalConstant_pos (b : CoefficientBounds c) {L : ℝ} (hL : 0 < L) :
    0 < rootLocalConstant b L := by
  exact mul_pos (logWeightConstant_pos b)
    (add_pos (div_pos (by norm_num) hL)
      (div_pos (by norm_num) (Real.sqrt_pos.mpr hL)))

lemma rpow_neg_three_halves {r : ℝ} (hr : 0 < r) :
    r ^ (-3 / 2 : ℝ) = 1 / (r * Real.sqrt r) := by
  rw [show (-3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num,
    Real.rpow_neg hr.le, Real.rpow_add hr, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [one_div]

/-- The reciprocal localization estimate inserted into the global square-root
logarithmic comparison. Its algebraic denominator is the same |p|^(3/2)
as the source's integration on the distant half-line. -/
theorem root_log_weight_local_of_moment_bounds (b : CoefficientBounds c)
    {N : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (labels : Fin N → ℝ) (hp : Monotone labels) (M H : ℝ)
    (hmass : ε * N ≤ M) (henergy : ε * ∑ a, (labels a) ^ 2 ≤ H)
    (i : Fin N) (hlarge : max 1 (16 * Real.sqrt (M / L)) ≤ |labels i|) :
    |Real.log (weight c (auxiliaryRoots L ε hL hε labels hp i)) -
      Real.log (weight c (labels i))| ≤
        rootLocalConstant b L * (M + Real.sqrt H) * |labels i| ^ (-3 / 2 : ℝ) := by
  have hM : 0 ≤ M := (mul_nonneg hε.le (Nat.cast_nonneg N)).trans hmass
  have hH : 0 ≤ H := (mul_nonneg hε.le
    (Finset.sum_nonneg (fun a _ => sq_nonneg (labels a)))).trans henergy
  have habs : 0 < |labels i| := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlarge)
  have hpi : labels i ≠ 0 := abs_pos.mp habs
  have hthreshold : 16 * Real.sqrt (ε * N / L) ≤ |labels i| :=
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hmass hL.le)) (by norm_num)).trans
        ((le_max_right _ _).trans hlarge)
  have hrecip := (auxiliary_root_localization L ε hL hε labels hp).2 i hpi hthreshold
  have h8 : 8 * ε * N / L ≤ (8 / L) * M := by
    calc
      _ = (8 / L) * (ε * N) := by ring
      _ ≤ (8 / L) * M := mul_le_mul_of_nonneg_left hmass (by positivity)
  have h4 : 4 * Real.sqrt ((ε * ∑ a, (labels a) ^ 2) / L) ≤
      (4 / Real.sqrt L) * Real.sqrt H := by
    calc
      _ ≤ 4 * Real.sqrt (H / L) := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right henergy hL.le)) (by norm_num)
      _ = _ := by rw [Real.sqrt_div hH]; ring
  have hnum : 8 * ε * N / L + 4 * Real.sqrt ((ε * ∑ a, (labels a) ^ 2) / L) ≤
      (8 / L + 4 / Real.sqrt L) * (M + Real.sqrt H) := by
    have hcross1 : 0 ≤ (8 / L) * Real.sqrt H := by positivity
    have hcross2 : 0 ≤ (4 / Real.sqrt L) * M := by positivity
    nlinarith only [h8, h4, hcross1, hcross2]
  calc
    |Real.log (weight c (auxiliaryRoots L ε hL hε labels hp i)) -
        Real.log (weight c (labels i))| ≤
        logWeightConstant b * |auxiliaryRoots L ε hL hε labels hp i - labels i| /
          Real.sqrt |labels i| := log_weight_reciprocal_distance b _ _ hpi
    _ ≤ logWeightConstant b *
        ((8 * ε * N / L + 4 * Real.sqrt ((ε * ∑ a, (labels a) ^ 2) / L)) / |labels i|) /
          Real.sqrt |labels i| := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrecip (logWeightConstant_pos b).le) (Real.sqrt_nonneg _)
    _ ≤ logWeightConstant b *
        (((8 / L + 4 / Real.sqrt L) * (M + Real.sqrt H)) / |labels i|) /
          Real.sqrt |labels i| := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum habs.le)
        (logWeightConstant_pos b).le) (Real.sqrt_nonneg _)
    _ = _ := by rw [rpow_neg_three_halves habs]; dsimp [rootLocalConstant]; ring

/-- A coarse bound including the zero label. It needs only the already proved
global logarithmic comparison, rather than a reciprocal label factor. -/
theorem root_weight_coarse_of_mass_bound (b : CoefficientBounds c)
    {N : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (labels : Fin N → ℝ) (hp : Monotone labels) (M : ℝ)
    (hmass : ε * N ≤ M) (i : Fin N) :
    |weight c (auxiliaryRoots L ε hL hε labels hp i) - weight c (labels i)| ≤
      2 * Real.exp (rootGlobalConstant b L * M ^ (1 / 4 : ℝ)) * weight c (labels i) := by
  let s := Real.log (weight c (auxiliaryRoots L ε hL hε labels hp i)) -
    Real.log (weight c (labels i))
  have hs := root_log_weight_global_of_mass_bound b L ε hL hε labels hp M hmass i
  have hexp : |Real.exp s - 1| ≤ 2 * Real.exp |s| := by
    calc
      |Real.exp s - 1| ≤ |Real.exp s| + |(1 : ℝ)| := abs_sub _ _
      _ = Real.exp s + 1 := by rw [abs_of_pos (Real.exp_pos s), abs_one]
      _ ≤ Real.exp |s| + Real.exp |s| := add_le_add
        (Real.exp_le_exp.mpr (le_abs_self s))
        (by simpa using Real.exp_le_exp.mpr (abs_nonneg s))
      _ = _ := by ring
  rw [fullWeight_difference_identity b _ _, abs_mul,
    abs_of_pos (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _)]
  calc
    weight c (labels i) * |Real.exp s - 1| ≤
        weight c (labels i) * (2 * Real.exp |s|) :=
      mul_le_mul_of_nonneg_left hexp
        (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _).le
    _ ≤ weight c (labels i) * (2 * Real.exp
        (rootGlobalConstant b L * M ^ (1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by norm_num))
        (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _).le
    _ = _ := by ring

def latticeComparisonConstant (L : ℝ) : ℝ := (1 + L / (2 * Real.pi)) ^ (3 / 2 : ℝ)

lemma latticeComparisonConstant_pos {L : ℝ} (hL : 0 < L) :
    0 < latticeComparisonConstant L := by
  exact Real.rpow_pos_of_pos (add_pos zero_lt_one (div_pos hL (by positivity))) _

/-- The label/bracket comparison on |ξ_m| ≥ 1, with a constant depending only
on L. The source's lattice normalization is retained literally. -/
lemma lattice_reciprocal_bracket {L : ℝ} (hL : 0 < L) (m : ℤ)
    (hm : 1 ≤ |2 * Real.pi * (m : ℝ) / L|) :
    |2 * Real.pi * (m : ℝ) / L| ^ (-3 / 2 : ℝ) ≤
      latticeComparisonConstant L / (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
  let r : ℝ := |2 * Real.pi * (m : ℝ) / L|
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hm
  have hscale : (m : ℝ) = L / (2 * Real.pi) * (2 * Real.pi * (m : ℝ) / L) := by
    field_simp [hL.ne', Real.pi_ne_zero]
  have habsm : |(m : ℝ)| = L / (2 * Real.pi) * r := by
    calc
      |(m : ℝ)| = |L / (2 * Real.pi) * (2 * Real.pi * (m : ℝ) / L)| := congrArg abs hscale
      _ = _ := by rw [abs_mul, abs_of_pos (div_pos hL (by positivity))]
  have hbr : Real.sqrt (1 + (m : ℝ) ^ 2) ≤ (1 + L / (2 * Real.pi)) * r := by
    calc
      Real.sqrt (1 + (m : ℝ) ^ 2) ≤ 1 + |(m : ℝ)| :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs (m : ℝ), abs_nonneg (m : ℝ)]⟩
      _ = 1 + L / (2 * Real.pi) * r := by rw [habsm]
      _ ≤ (1 + L / (2 * Real.pi)) * r := by dsimp [r] at *; nlinarith only [hm]
  have hbrpow : 0 < (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by positivity)) _
  have hrpow : 0 < r ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr _
  have hcompare : (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) ≤
      latticeComparisonConstant L * r ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ ((1 + L / (2 * Real.pi)) * r) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hbr (by norm_num)
      _ = _ := Real.mul_rpow (by positivity) hr.le
  apply (le_div_iff₀ hbrpow).2
  rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg hr.le]
  have hd := (div_le_iff₀ hrpow).2 hcompare
  simpa only [div_eq_mul_inv, mul_comm] using hd

def rootLargeConstant (b : CoefficientBounds c) (L : ℝ) : ℝ :=
  rootLocalConstant b L * latticeComparisonConstant L

lemma rootLargeConstant_pos (b : CoefficientBounds c) {L : ℝ} (hL : 0 < L) :
    0 < rootLargeConstant b L :=
  mul_pos (rootLocalConstant_pos b hL) (latticeComparisonConstant_pos hL)

/-- S4-009: the unchanged full weight at a distant canonical root. -/
theorem root_weight_large_label_of_moment_bounds (b : CoefficientBounds c)
    {N : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (labels : Fin N → ℝ) (hp : Monotone labels) (M H : ℝ)
    (hmass : ε * N ≤ M) (henergy : ε * ∑ a, (labels a) ^ 2 ≤ H)
    (i : Fin N) (m : ℤ) (hlabel : labels i = 2 * Real.pi * (m : ℝ) / L)
    (hlarge : max 1 (16 * Real.sqrt (M / L)) ≤ |labels i|) :
    |weight c (auxiliaryRoots L ε hL hε labels hp i) - weight c (labels i)| ≤
      rootLargeConstant b L * Real.exp (rootGlobalConstant b L * M ^ (1 / 4 : ℝ)) *
        (M + Real.sqrt H) * weight c (labels i) /
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
  have hM : 0 ≤ M := (mul_nonneg hε.le (Nat.cast_nonneg N)).trans hmass
  have hglobal := root_log_weight_global_of_mass_bound b L ε hL hε labels hp M hmass i
  have hlocal := root_log_weight_local_of_moment_bounds b L ε hL hε labels hp M H
    hmass henergy i hlarge
  have hgeom : |labels i| ^ (-3 / 2 : ℝ) ≤ latticeComparisonConstant L /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
    rw [hlabel]
    exact lattice_reciprocal_bracket hL m (by simpa only [← hlabel] using
      (le_max_left 1 (16 * Real.sqrt (M / L))).trans hlarge)
  have hw := (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper (labels i)).le
  have hprod := mul_le_mul (Real.exp_le_exp.mpr hglobal) hlocal (abs_nonneg _)
    (Real.exp_pos _).le
  calc
    |weight c (auxiliaryRoots L ε hL hε labels hp i) - weight c (labels i)| ≤
        weight c (labels i) *
          (Real.exp (rootGlobalConstant b L * M ^ (1 / 4 : ℝ)) *
            (rootLocalConstant b L * (M + Real.sqrt H) * |labels i| ^ (-3 / 2 : ℝ))) :=
      (fullWeight_difference_log_bound b _ _).trans (mul_le_mul_of_nonneg_left hprod hw)
    _ ≤ weight c (labels i) *
          (Real.exp (rootGlobalConstant b L * M ^ (1 / 4 : ℝ)) *
            (rootLocalConstant b L * (M + Real.sqrt H) *
              (latticeComparisonConstant L /
                (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgeom
            (mul_nonneg (rootLocalConstant_pos b hL).le (add_nonneg hM (Real.sqrt_nonneg H))))
          (Real.exp_pos _).le) hw
    _ = _ := by dsimp [rootLargeConstant]; ring

/-- A positive constant chosen only from the already proved bounded-label
geometry. It is independent of the roots, actions, and ε. -/
def rootSmallConstant (L : ℝ) (hL : 0 < L) : ℝ :=
  2 * Classical.choose (bounded_label_bracket L hL)

lemma rootSmallConstant_pos (L : ℝ) (hL : 0 < L) : 0 < rootSmallConstant L hL :=
  mul_pos (by norm_num) (Classical.choose_spec (bounded_label_bracket L hL)).1

/-- S4-010, including m=0. The geometric constant is fixed before any mass,
occupation, or positive coupling parameter is supplied. -/
theorem root_weight_small_label_of_mass_bound (b : CoefficientBounds c)
    {N : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (labels : Fin N → ℝ) (hp : Monotone labels) (M : ℝ)
    (hmass : ε * N ≤ M) (i : Fin N) (m : ℤ)
    (hlabel : labels i = 2 * Real.pi * (m : ℝ) / L)
    (hsmall : |labels i| < max 1 (16 * Real.sqrt (M / L))) :
    |weight c (auxiliaryRoots L ε hL hε labels hp i) - weight c (labels i)| ≤
      rootSmallConstant L hL * Real.exp (rootGlobalConstant b L * M ^ (1 / 4 : ℝ)) *
        (1 + M) * weight c (labels i) /
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
  have hM : 0 ≤ M := (mul_nonneg hε.le (Nat.cast_nonneg N)).trans hmass
  have hbr := (Classical.choose_spec (bounded_label_bracket L hL)).2 M hM m
    (by simpa only [← hlabel] using hsmall)
  have hbrpos : 0 < (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by positivity)) _
  have hw := (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper (labels i)).le
  have hcoarse := root_weight_coarse_of_mass_bound b L ε hL hε labels hp M hmass i
  apply (le_div_iff₀ hbrpos).2
  calc
    |weight c (auxiliaryRoots L ε hL hε labels hp i) - weight c (labels i)| *
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) ≤
        (2 * Real.exp (rootGlobalConstant b L * M ^ (1 / 4 : ℝ)) * weight c (labels i)) *
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hcoarse hbrpos.le
    _ ≤ (2 * Real.exp (rootGlobalConstant b L * M ^ (1 / 4 : ℝ)) * weight c (labels i)) *
        (Classical.choose (bounded_label_bracket L hL) * (1 + M)) :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = _ := by dsimp [rootSmallConstant]; ring

/-- The finite-root full-weight estimate S4-011. C and γ are fixed before
N, ε, labels, M, H and the particle/mode pair. The hypotheses hmass and
henergy are merely domination of the literal finite sums, discharged for
floor occupations by their coupling identities. No root estimate is assumed. -/
theorem root_weight_bound_of_moment_bounds (b : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∃ γ : ℝ, 0 < γ ∧
      ∀ {N : ℕ} (ε : ℝ) (hε : 0 < ε) (labels : Fin N → ℝ) (hp : Monotone labels)
        (M H : ℝ), ε * N ≤ M → (ε * ∑ a, (labels a) ^ 2) ≤ H →
        ∀ (i : Fin N) (m : ℤ), labels i = 2 * Real.pi * (m : ℝ) / L →
          |weight c (auxiliaryRoots L ε hL hε labels hp i) - weight c (labels i)| ≤
            C * Real.exp (γ * M ^ (1 / 4 : ℝ)) * (1 + M + Real.sqrt H) *
              weight c (labels i) / (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
  refine ⟨rootLargeConstant b L + rootSmallConstant L hL,
    add_pos (rootLargeConstant_pos b hL) (rootSmallConstant_pos L hL),
    rootGlobalConstant b L, rootGlobalConstant_pos b hL, ?_⟩
  intro N ε hε labels hp M H hmass henergy i m hlabel
  have hM : 0 ≤ M := (mul_nonneg hε.le (Nat.cast_nonneg N)).trans hmass
  have htotal : 0 ≤ 1 + M + Real.sqrt H := by positivity
  have hw := (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper (labels i)).le
  have hden : 0 ≤ (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  by_cases hlarge : max 1 (16 * Real.sqrt (M / L)) ≤ |labels i|
  · apply (root_weight_large_label_of_moment_bounds b L ε hL hε labels hp M H
      hmass henergy i m hlabel hlarge).trans
    apply div_le_div_of_nonneg_right _ hden
    apply mul_le_mul_of_nonneg_right _ hw
    apply mul_le_mul
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (rootSmallConstant_pos L hL).le)
        (Real.exp_pos _).le)
      (by linarith : M + Real.sqrt H ≤ 1 + M + Real.sqrt H)
      (by positivity)
      (mul_nonneg
        (add_pos (rootLargeConstant_pos b hL) (rootSmallConstant_pos L hL)).le
        (Real.exp_pos _).le)
  · apply (root_weight_small_label_of_mass_bound b L ε hL hε labels hp M
      hmass i m hlabel (lt_of_not_ge hlarge)).trans
    apply div_le_div_of_nonneg_right _ hden
    apply mul_le_mul_of_nonneg_right _ hw
    apply mul_le_mul
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (rootLargeConstant_pos b hL).le)
        (Real.exp_pos _).le)
      (le_add_of_nonneg_right (Real.sqrt_nonneg H))
      (by positivity)
      (mul_nonneg
        (add_pos (rootLargeConstant_pos b hL) (rootSmallConstant_pos L hL)).le
        (Real.exp_pos _).le)

/-- The source full-weight root bound for the literal floor occupation
configuration of every admissible action sequence. The original admissibility
sum proves mass and energy summability before those real sums are used. The
same constants work for every ε>0, and an empty configuration is vacuous. -/
theorem coupled_root_weight_bound (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∃ γ : ℝ, 0 < γ ∧
      ∀ (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
        (hS : Summable (fun m : ℤ =>
          weight c (2 * Real.pi * (m : ℝ) / L) * E m /
            (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))) (ε : ℝ) (hε : 0 < ε),
        let hs := (admissible_mass_energy_summable b L hL E hE hS).1
        let n := occupationConfiguration E hE hs ε
        ∀ i : Fin (configurationSize n),
          |weight c (auxiliaryRoots L ε hL hε (configurationLabels L n)
              (configurationLabels_monotone L hL n) i) - weight c (configurationLabels L n i)| ≤
            C * Real.exp (γ * (∑' m : ℤ, E m) ^ (1 / 4 : ℝ)) *
              (1 + (∑' m : ℤ, E m) + Real.sqrt
                (∑' m : ℤ, (2 * Real.pi * (m : ℝ) / L) ^ 2 * E m)) *
              weight c (configurationLabels L n i) /
                (Real.sqrt (1 + (configurationMode n i : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, γ, hγ, hbound⟩ := root_weight_bound_of_moment_bounds b L hL
  refine ⟨C, hC, γ, hγ, ?_⟩
  intro E hE hS ε hε
  dsimp only
  intro i
  let hs := (admissible_mass_energy_summable b L hL E hE hS).1
  let n := occupationConfiguration E hE hs ε
  exact hbound ε hε (configurationLabels L n) (configurationLabels_monotone L hL n)
    (∑' m : ℤ, E m) (∑' m : ℤ, (2 * Real.pi * (m : ℝ) / L) ^ 2 * E m)
    (occupationConfiguration_mass_le E hE hs hε)
    (occupationConfiguration_energy_le L E hE hs
      (admissible_mass_energy_summable b L hL E hE hS).2 hε)
    i (configurationMode n i) rfl

end LiebLiniger.FixedPeriod.Spectral
