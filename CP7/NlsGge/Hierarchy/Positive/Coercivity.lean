import NlsGge.Hierarchy.RiccatiLeadingComponentsAfterHomogeneousRecurrenceAfterDirectLowDegreeProof
import NlsGge.Hierarchy.RiccatiRecurrenceBidegreeInductionThird
import NlsGge.Hierarchy.Positive.Interpolation
import NlsGge.Hierarchy.Positive.Densities
import NlsGge.Hierarchy.Positive.TopGrades

/-!
# Fixed-order coercivity: analytic prerequisites


`thm:IN-FIXED-CHARGE-COERCIVITY`. The proof uses the actual Riccati
polynomial for the first component, its finite differential-weight support,
the certified homogeneous periodic interpolation, and finite absorption.
-/

set_option autoImplicit false

open scoped ContDiff
open MeasureTheory

namespace NlsGge.Hierarchy.Positive

private theorem contDiff_conj {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x => star (u x)) :=
  ((starL ℝ : ℂ ≃L⋆[ℝ] ℂ).toContinuousLinearMap.contDiff).comp hu

private theorem contDiff_deriv {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (deriv u) := ContDiff.iterate_deriv 1 hu

/-- Smoothness of each actual Jacobi component. -/
theorem contDiff_gradedComponent {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j m : ℕ) :
    ContDiff ℝ ∞ (fun x => gradedComponent j m u x) := by
  induction j generalizing m with
  | zero =>
      by_cases hm : m = 1
      · subst m
        simpa only [gradedComponent_zero_one, starRingEnd_apply] using (contDiff_conj hu)
      · simpa only [gradedComponent_zero_of_ne u m hm] using
          (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)))
  | succ j ih =>
      by_cases hm : m = 0
      · subst m
        simpa only [gradedComponent_grade_zero] using
          (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)))
      · have heq : (fun x => gradedComponent (j + 1) m u x) =
            (fun x => -(Complex.I / (m : ℂ)) * deriv (fun y => gradedComponent j m u y) x +
              Complex.I * star (u x) * gradedComponent j (m - 1) u x -
              Complex.I * u x * gradedComponent j (m + 1) u x) := by
          funext x
          exact gradedComponent_succ j m (by omega) u x
        rw [heq]
        exact ((contDiff_const.mul (contDiff_deriv (ih m))).add
          ((contDiff_const.mul (contDiff_conj hu)).mul (ih (m - 1)))).sub
          ((contDiff_const.mul hu).mul (ih (m + 1)))

/-- All charge integrands are integrable before interval identities are used. -/
theorem continuous_density {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    Continuous (density j u) := by
  unfold density
  exact continuous_finsetSum _ fun m _ => (contDiff_gradedComponent hu j m).continuous.norm.pow 2

theorem periodCharge_nonneg (j : ℕ) (L : ℝ) (hL : 0 ≤ L) (u : ℝ → ℂ) :
    0 ≤ periodCharge j L u :=
  intervalIntegral.integral_nonneg hL (fun x _ => density_nonneg j u x)

/-- Retaining the top grade controls the undifferentiated endpoint. -/
theorem integral_field_pow_le_periodCharge
    (j : ℕ) (L : ℝ) (hL : 0 ≤ L) (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) :
    (∫ x in (0 : ℝ)..L, ‖u x‖ ^ (2 * j + 2)) ≤ periodCharge j L u := by
  exact intervalIntegral.integral_mono_on hL
    ((hu.continuous.norm.pow _).intervalIntegrable _ _)
    ((continuous_density hu j).intervalIntegrable _ _)
    (fun x _ => top_two_grades.2.2.1 u hu j x)

/-- Retaining the first grade controls its genuine Riccati coefficient. -/
theorem integral_riccati_sq_le_periodCharge
    (j : ℕ) (L : ℝ) (hL : 0 ≤ L) (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) :
    (∫ x in (0 : ℝ)..L, ‖riccatiCoefficient u (j + 1) x‖ ^ 2) ≤
      periodCharge j L u := by
  have hn : (fun x => ‖riccatiCoefficient u (j + 1) x‖) =
      (fun x => ‖gradedComponent j 1 u x‖) := by
    funext x
    have hh := congrArg norm (riccati_first_component hu j x)
    simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_I] using hh
  have hc : Continuous (fun x => ‖riccatiCoefficient u (j + 1) x‖) := by
    rw [hn]
    exact (contDiff_gradedComponent hu j 1).continuous.norm
  exact intervalIntegral.integral_mono_on hL
    ((hc.pow 2).intervalIntegrable _ _)
    ((continuous_density hu j).intervalIntegrable _ _)
    (fun x _ => riccati_sq_le_density hu j x)

/-- The approved coercivity conclusion at order zero, with the same constant
for its individual integral and its doubled endpoint sum. -/
theorem fixed_charge_coercivity_zero :
    ∃ C : ℝ,
      (∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        ∀ k : ℕ, k ≤ 0 →
          ∫ x in (0 : ℝ)..L, ‖iteratedDeriv k u x‖ ^
              ((2 * ((0 : ℝ) + 1)) / ((k : ℝ) + 1)) ≤ C * periodCharge 0 L u) ∧
      (∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        (∫ x in (0 : ℝ)..L, ‖iteratedDeriv 0 u x‖ ^ 2) +
          (∫ x in (0 : ℝ)..L, ‖u x‖ ^ (2 * 0 + 2)) ≤ C * periodCharge 0 L u) := by
  refine ⟨2, ?_, ?_⟩
  · intro L u hL _ _ k hk
    have hk0 : k = 0 := by omega
    subst k
    norm_num only [Nat.cast_zero, zero_add, mul_one, div_one, Real.rpow_two,
      iteratedDeriv_zero]
    rw [← periodCharge_zero]
    have hQ := periodCharge_nonneg 0 L hL.le u
    linarith only [hQ]
  · intro L u _ _ _
    simp only [iteratedDeriv_zero, mul_zero, zero_add, ← periodCharge_zero]
    ring_nf
    exact le_rfl

/-- At order one the density is exactly the two endpoint squares. -/
theorem integral_endpoints_one (L : ℝ) (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) :
    (∫ x in (0 : ℝ)..L, ‖iteratedDeriv 1 u x‖ ^ 2) +
      (∫ x in (0 : ℝ)..L, ‖u x‖ ^ 4) = periodCharge 1 L u := by
  rw [periodCharge_one, iteratedDeriv_one, intervalIntegral.integral_add]
  · exact ((contDiff_deriv hu).continuous.norm.pow 2).intervalIntegrable _ _
  · exact (hu.continuous.norm.pow 4).intervalIntegrable _ _

/-- The approved coercivity conclusion at order one follows from the exact
normalization, without any period-dependent bound. -/
theorem fixed_charge_coercivity_one :
    ∃ C : ℝ,
      (∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        ∀ k : ℕ, k ≤ 1 →
          ∫ x in (0 : ℝ)..L, ‖iteratedDeriv k u x‖ ^
              ((2 * ((1 : ℝ) + 1)) / ((k : ℝ) + 1)) ≤ C * periodCharge 1 L u) ∧
      (∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        (∫ x in (0 : ℝ)..L, ‖iteratedDeriv 1 u x‖ ^ 2) +
          (∫ x in (0 : ℝ)..L, ‖u x‖ ^ (2 * 1 + 2)) ≤ C * periodCharge 1 L u) := by
  refine ⟨1, ?_, ?_⟩
  · intro L u hL hu _ k hk
    have hD : 0 ≤ ∫ x in (0 : ℝ)..L, ‖iteratedDeriv 1 u x‖ ^ 2 :=
      intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
    have hA : 0 ≤ ∫ x in (0 : ℝ)..L, ‖u x‖ ^ 4 :=
      intervalIntegral.integral_nonneg hL.le (fun x _ => by positivity)
    have h := integral_endpoints_one L u hu
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · norm_num only [Nat.cast_zero, zero_add, mul_one, div_one, Real.rpow_natCast,
        iteratedDeriv_zero, one_mul]
      simp_rw [Real.rpow_ofNat]
      change (∫ x in (0 : ℝ)..L, ‖u x‖ ^ (4 : ℕ)) ≤ periodCharge 1 L u
      calc
        _ ≤ (∫ x in (0 : ℝ)..L, ‖iteratedDeriv 1 u x‖ ^ 2) +
            (∫ x in (0 : ℝ)..L, ‖u x‖ ^ 4) := le_add_of_nonneg_left hD
        _ = _ := h
    · norm_num only [Nat.cast_one, one_add_one_eq_two, mul_two, div_self, OfNat.ofNat_ne_zero,
        one_mul, Real.rpow_two]
      linarith only [h, hA]
  · intro L u _ hu _
    norm_num only [one_mul, mul_one, Nat.reduceAdd]
    exact (integral_endpoints_one L u hu).le

open NlsGge.HierarchyRiccati.Core in
/-- The literal finite nonlinear remainder after subtracting the unique
linear term of the actual first Riccati/Jacobi component. -/
noncomputable def firstComponentRemainder (j : ℕ) : Poly :=
  p (j + 1) + MvPolynomial.X (true, j)

open NlsGge.HierarchyRiccati.Core in
/-- Every remainder monomial has the source differential weight, and no
constant or linear term survives. This is a statement about the actual
recursive polynomial, not an assumed model of a remainder. -/
theorem firstComponentRemainder_support (j : ℕ) (m : Jet →₀ ℕ)
    (hm : m ∈ (firstComponentRemainder j).support) :
    2 ≤ m.degree ∧ riccatiJetWeightHomAfterComponents m = j + 1 := by
  classical
  have hn : (firstComponentRemainder j).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hweight : riccatiJetWeightHomAfterComponents m = j + 1 := by
    have hmem : m ∈ (p (j + 1)).support ∪ (MvPolynomial.X (true, j) : Poly).support :=
      MvPolynomial.support_add hm
    rcases Finset.mem_union.mp hmem with hp | hx
    · exact congrArg Prod.fst (riccati_p_has_bidegree_after_components (j + 1) (by omega) m hp)
    · simp only [MvPolynomial.support_X, Finset.mem_singleton] at hx
      subst m
      exact riccatiJetWeightHomAfterComponents_single (true, j)
  have hdeg0 : m.degree ≠ 0 := by
    intro h0
    have hm0 := (Finsupp.degree_eq_zero_iff m).mp h0
    rw [hm0, map_zero] at hweight
    omega
  have hdeg1 : m.degree ≠ 1 := by
    intro h1
    have hp1 := congrArg (fun Q : Poly => Q.coeff m)
      (p_linear_homogeneous_component (j + 1) (by omega))
    simp only [MvPolynomial.coeff_homogeneousComponent, h1, ↓reduceIte,
      Nat.add_sub_cancel, MvPolynomial.coeff_neg] at hp1
    apply hn
    simp only [firstComponentRemainder, MvPolynomial.coeff_add, hp1, neg_add_cancel]
  exact ⟨by omega, hweight⟩

open NlsGge.HierarchyRiccati.Core in
/-- Every individual derivative in the finite nonlinear remainder is
strictly below the top order that will be absorbed. -/
theorem firstComponentRemainder_order_lt (j : ℕ) (m : Jet →₀ ℕ)
    (hm : m ∈ (firstComponentRemainder j).support) (v : Jet) (hv : v ∈ m.support) :
    v.2 < j := by
  have hsup := firstComponentRemainder_support j m hm
  have hvk : v.2 ≤ m.sum (fun w e => e * w.2) := by
    exact Finsupp.le_weight_of_ne_zero' (w := fun w : Jet => w.2)
      (Finsupp.mem_support_iff.mp hv)
  have heq : riccatiJetWeightHomAfterComponents m = m.degree + m.sum (fun w e => e * w.2) := by
    change (∑ w ∈ m.support, m w * (w.2 + 1)) =
      m.degree + ∑ w ∈ m.support, m w * w.2
    rw [Finsupp.degree_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    ring
  omega

/-- The elementary sublinear-power absorption used after interpolation.
The constant is chosen before either nonnegative endpoint integral. -/
theorem sublinear_power_absorption (t c eps : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hc : 0 ≤ c) (heps : 0 < eps) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A D : ℝ, 0 ≤ A → 0 ≤ D →
      c * A ^ (1 - t) * D ^ t ≤ eps * D + C * A := by
  let delta : ℝ := eps / (c + 1)
  have hdelta : 0 < delta := div_pos heps (by linarith only [hc])
  have htend : Filter.Tendsto (fun x : ℝ => x ^ (t - 1)) Filter.atTop (nhds 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr ht1)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds hdelta))
  let T : ℝ := max B 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcde : c * delta ≤ eps := by
    dsimp only [delta]
    rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hc] : 0 < c + 1)]
    nlinarith only [heps]
  have hscalar : ∀ x : ℝ, 0 ≤ x → c * x ^ t ≤ eps * x + c * T ^ t := by
    intro x hx
    by_cases hxT : x ≤ T
    · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxT ht0) hc).trans
        (le_add_of_nonneg_left (mul_nonneg heps.le hx))
    · have hTx : T < x := lt_of_not_ge hxT
      have hxpos := hT.trans hTx
      have hbound : x ^ (t - 1) ≤ delta :=
        (hB x ((le_max_left B 1).trans hTx.le)).le
      have hpow : x ^ t = x ^ (t - 1) * x := by
        calc
          _ = x ^ ((t - 1) + 1) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hxpos, Real.rpow_one]
      rw [hpow]
      calc
        _ ≤ (c * delta) * x := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hc) hx
        _ ≤ eps * x := mul_le_mul_of_nonneg_right hcde hx
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  refine ⟨c * T ^ t, by positivity, fun A D hA hD => ?_⟩
  by_cases hAz : A = 0
  · subst A
    rw [Real.zero_rpow (sub_pos.mpr ht1).ne']
    simp only [mul_zero, zero_mul, add_zero]
    positivity
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    have hr := mul_le_mul_of_nonneg_right (hscalar (D / A) (div_nonneg hD hA)) hA
    have heq : A ^ (1 - t) * D ^ t = (D / A) ^ t * A := by
      rw [Real.rpow_sub hAp, Real.rpow_one, Real.div_rpow hD hA]
      ring
    rw [mul_assoc c, heq]
    convert hr using 1 <;> field_simp

/-- Convert a finite norm on the period cell back to its power integral. -/
theorem interval_integral_norm_rpow (L p : ℝ) (hL : 0 ≤ L) (hp : 0 < p)
    (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal p)
      (volume.restrict (Set.Ioc 0 L))) :
    (∫ x in (0 : ℝ)..L, ‖f x‖ ^ p) =
      (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Set.Ioc 0 L))).toReal ^ p := by
  rw [intervalIntegral.integral_of_le hL]
  exact integral_norm_rpow_eq_toReal_eLpNorm_rpow f _ p hp hf

/-- The integral form of the certified periodic interpolation inequality.
Its top-order exponent is strictly sublinear for every interior derivative. -/
theorem periodic_integral_interpolation_interior
    (j k : ℕ) (hk : 0 < k) (hkj : k < j) :
    let beta : ℝ := (k : ℝ) * ((j : ℝ) + 1) / ((j : ℝ) * ((k : ℝ) + 1))
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℝ) (u : ℝ → ℂ), 0 < L →
      ContDiff ℝ ∞ u → Function.Periodic u L →
      (∫ x in (0 : ℝ)..L, ‖iteratedDeriv k u x‖ ^
        (2 * ((j : ℝ) + 1) / ((k : ℝ) + 1))) ≤
        B * (∫ x in (0 : ℝ)..L, ‖u x‖ ^ (2 * j + 2)) ^ (1 - beta) *
          (∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2) ^ beta := by
  let beta : ℝ := (k : ℝ) * ((j : ℝ) + 1) / ((j : ℝ) * ((k : ℝ) + 1))
  let p : ℝ := 2 * ((j : ℝ) + 1) / ((k : ℝ) + 1)
  let c : ℝ := (2 * (j : ℝ) + 1) ^ ((k : ℝ) * ((j : ℝ) - (k : ℝ)) / 2)
  have hjR : (0 : ℝ) < j := by exact_mod_cast (lt_trans hk hkj)
  have hp : 0 < p := by dsimp [p]; positivity
  refine ⟨c ^ p, Real.rpow_nonneg (by dsimp [c]; positivity) _, fun L u hL hu hper => ?_⟩
  let mu : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  let a : ℝ := (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ) + 2)) mu).toReal
  let d : ℝ := (eLpNorm (iteratedDeriv j u) 2 mu).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hi := period_independent_interpolation j k (by omega) (by omega) L hL u hu hper
  simp only [show k ≠ 0 by omega, show k ≠ j by omega, ↓reduceIte] at hi
  change (eLpNorm (iteratedDeriv k u) (ENNReal.ofReal p) mu).toReal ≤
    c * a ^ (1 - (k : ℝ) / (j : ℝ)) * d ^ ((k : ℝ) / (j : ℝ)) at hi
  have hpint := interval_integral_norm_rpow L p hL.le hp (iteratedDeriv k u)
    (memLp_iteratedDeriv_periodCell u hu k L (ENNReal.ofReal p))
  have hA : (∫ x in (0 : ℝ)..L, ‖u x‖ ^ (2 * j + 2)) =
      a ^ (2 * (j : ℝ) + 2) := by
    have hh := interval_integral_norm_rpow L (2 * (j : ℝ) + 2) hL.le (by positivity) u
      (by simpa only [iteratedDeriv_zero] using
        memLp_iteratedDeriv_periodCell u hu 0 L (ENNReal.ofReal (2 * (j : ℝ) + 2)))
    convert hh using 1
    congr 1
    funext x
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hD : (∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2) = d ^ (2 : ℝ) := by
    have hh := interval_integral_norm_rpow L 2 hL.le (by norm_num) (iteratedDeriv j u)
      (by simpa only [ENNReal.ofReal_ofNat] using memLp_iteratedDeriv_periodCell u hu j L 2)
    simpa only [Real.rpow_two, ENNReal.ofReal_ofNat] using hh
  change (∫ x in (0 : ℝ)..L, ‖iteratedDeriv k u x‖ ^ p) ≤ _
  rw [hpint, hA, hD]
  have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hi hp.le
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hd _),
    Real.mul_rpow hc (Real.rpow_nonneg ha _),
    ← Real.rpow_mul ha, ← Real.rpow_mul hd, ← Real.rpow_mul ha, ← Real.rpow_mul hd]
  congr 2
  · simp only [p]
    field_simp [hjR.ne']
    ring
  · simp only [p]
    field_simp [hjR.ne']

/-- Every sub-top power integral can be absorbed with an arbitrarily small
top-order coefficient, uniformly in the physical period. -/
theorem periodic_integral_absorption (j k : ℕ) (hkj : k < j)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (u : ℝ → ℂ), 0 < L →
      ContDiff ℝ ∞ u → Function.Periodic u L →
      (∫ x in (0 : ℝ)..L, ‖iteratedDeriv k u x‖ ^
        (2 * ((j : ℝ) + 1) / ((k : ℝ) + 1))) ≤
        eps * (∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2) +
          C * (∫ x in (0 : ℝ)..L, ‖u x‖ ^ (2 * j + 2)) := by
  by_cases hk0 : k = 0
  · subst k
    refine ⟨1, zero_le_one, fun L u hL _ _ => ?_⟩
    have hD : 0 ≤ ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2 :=
      intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
    simp only [Nat.cast_zero, zero_add, div_one, iteratedDeriv_zero, one_mul]
    have hexp : 2 * ((j : ℝ) + 1) = ((2 * j + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp]
    simp_rw [Real.rpow_natCast]
    exact le_add_of_nonneg_left (mul_nonneg heps.le hD)
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    obtain ⟨B, hB, hi⟩ := periodic_integral_interpolation_interior j k hk hkj
    let beta : ℝ := (k : ℝ) * ((j : ℝ) + 1) / ((j : ℝ) * ((k : ℝ) + 1))
    have hjR : (0 : ℝ) < j := by exact_mod_cast (lt_trans hk hkj)
    have hbeta0 : 0 ≤ beta := by dsimp [beta]; positivity
    have hbeta1 : beta < 1 := by
      dsimp only [beta]
      rw [div_lt_one (by positivity)]
      have hkR : (k : ℝ) < j := by exact_mod_cast hkj
      nlinarith only [hkR]
    obtain ⟨C, hC, hy⟩ := sublinear_power_absorption beta B eps hbeta0 hbeta1 hB heps
    refine ⟨C, hC, fun L u hL hu hp => (hi L u hL hu hp).trans ?_⟩
    exact hy _ _ (intervalIntegral.integral_nonneg hL.le (fun x _ => by positivity))
      (intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _))

open NlsGge.HierarchyRiccati.Core in
/-- The finite weighted AM-GM form of the source monomial Hölder bound.
Applying weighted Young before integration yields the same power integrals
as applying Hölder and then weighted Young. -/
theorem weighted_monomial_sq_le (j : ℕ) (m : Jet →₀ ℕ)
    (hm : riccatiJetWeightHomAfterComponents m = j + 1)
    (z : Jet → ℝ) (hz : ∀ v, 0 ≤ z v) :
    (∏ v ∈ m.support, z v ^ m v) ^ 2 ≤
      ∑ v ∈ m.support, ((m v : ℝ) * ((v.2 : ℝ) + 1) / ((j : ℝ) + 1)) *
        z v ^ (2 * ((j : ℝ) + 1) / ((v.2 : ℝ) + 1)) := by
  classical
  let w : Jet → ℝ := fun v => (m v : ℝ) * ((v.2 : ℝ) + 1) / ((j : ℝ) + 1)
  let p : Jet → ℝ := fun v => 2 * ((j : ℝ) + 1) / ((v.2 : ℝ) + 1)
  have hw : ∑ v ∈ m.support, w v = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    have hsum : (∑ v ∈ m.support, (m v : ℝ) * ((v.2 : ℝ) + 1)) = (j : ℝ) + 1 := by
      change (∑ v ∈ m.support, m v * (v.2 + 1)) = j + 1 at hm
      exact_mod_cast hm
    rw [hsum, div_self (by positivity : (j : ℝ) + 1 ≠ 0)]
  have hy := Real.geom_mean_le_arith_mean_weighted m.support w (fun v => z v ^ p v)
    (fun v _ => by dsimp [w]; positivity) hw (fun v _ => Real.rpow_nonneg (hz v) _)
  have hprod : (∏ v ∈ m.support, (z v ^ p v) ^ w v) =
      (∏ v ∈ m.support, z v ^ m v) ^ 2 := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro v _
    rw [← Real.rpow_mul (hz v), ← pow_mul, ← Real.rpow_natCast]
    congr 1
    dsimp [p, w]
    push_cast
    field_simp
  rw [← hprod]
  exact hy

theorem iteratedDeriv_conj_eq (u : ℝ → ℂ) (j : ℕ) :
    iteratedDeriv j (fun x => star (u x)) = fun x => star (iteratedDeriv j u x) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      funext x
      exact deriv.star

open NlsGge.HierarchyRiccati.Core in
theorem norm_riccatiJetFunction_eq (u : ℝ → ℂ) (v : Jet) (x : ℝ) :
    ‖riccatiJetFunction u v x‖ = ‖iteratedDeriv v.2 u x‖ := by
  unfold riccatiJetFunction
  split
  · rw [iteratedDeriv_conj_eq]
    exact norm_star _
  · rfl

open NlsGge.HierarchyRiccati.Core in
theorem top_derivative_sq_le_riccati_and_remainder (j : ℕ) (u : ℝ → ℂ) (x : ℝ) :
    ‖iteratedDeriv j u x‖ ^ 2 ≤ 2 * ‖riccatiCoefficient u (j + 1) x‖ ^ 2 +
      2 * ‖riccatiJetEvaluation u x (firstComponentRemainder j)‖ ^ 2 := by
  have heq : riccatiJetEvaluation u x (firstComponentRemainder j) =
      riccatiCoefficient u (j + 1) x + star (iteratedDeriv j u x) := by
    simp only [firstComponentRemainder, riccatiCoefficient, riccatiJetEvaluation,
      map_add, polynomialEvaluation_X, riccatiJetFunction, ↓reduceIte,
      iteratedDeriv_conj_eq]
  have hnorm : ‖iteratedDeriv j u x‖ ≤
      ‖riccatiJetEvaluation u x (firstComponentRemainder j)‖ +
        ‖riccatiCoefficient u (j + 1) x‖ := by
    calc
      _ = ‖riccatiJetEvaluation u x (firstComponentRemainder j) -
          riccatiCoefficient u (j + 1) x‖ := by rw [heq, add_sub_cancel_left, norm_star]
      _ ≤ _ := norm_sub_le _ _
  nlinarith only [sq_nonneg (‖riccatiJetEvaluation u x (firstComponentRemainder j)‖ -
    ‖riccatiCoefficient u (j + 1) x‖), hnorm,
    norm_nonneg (iteratedDeriv j u x), norm_nonneg (riccatiJetEvaluation u x (firstComponentRemainder j)),
    norm_nonneg (riccatiCoefficient u (j + 1) x)]

open NlsGge.HierarchyRiccati.Core in
/-- A fixed-order bound for the literal finite remainder. Weighted AM-GM
is applied before integrating; it is the weighted Young consequence of
the source's finite monomial Hölder step, with the same exponents. -/
theorem firstComponentRemainder_pointwise_bound (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : ℝ → ℂ) (x : ℝ),
      ‖riccatiJetEvaluation u x (firstComponentRemainder j)‖ ^ 2 ≤
        B * ∑ k ∈ Finset.range j, ‖iteratedDeriv k u x‖ ^
          (2 * ((j : ℝ) + 1) / ((k : ℝ) + 1)) := by
  classical
  let P := firstComponentRemainder j
  let c : (Jet →₀ ℕ) → ℝ := fun m => ‖(P.coeff m : ℂ)‖
  refine ⟨(P.support.card : ℝ) * ∑ m ∈ P.support, c m ^ 2, by positivity, fun u x => ?_⟩
  let T : ℝ := ∑ k ∈ Finset.range j, ‖iteratedDeriv k u x‖ ^
    (2 * ((j : ℝ) + 1) / ((k : ℝ) + 1))
  have hT : 0 ≤ T := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (norm_nonneg _) _
  have hmono (m : Jet →₀ ℕ) (hm : m ∈ P.support) :
      (∏ v ∈ m.support, ‖riccatiJetFunction u v x‖ ^ m v) ^ 2 ≤ T := by
    have hs := firstComponentRemainder_support j m hm
    have hw : (∑ v ∈ m.support, (m v : ℝ) * ((v.2 : ℝ) + 1) / ((j : ℝ) + 1)) = 1 := by
      rw [← Finset.sum_div]
      have hh : (∑ v ∈ m.support, (m v : ℝ) * ((v.2 : ℝ) + 1)) = (j : ℝ) + 1 := by
        have hn := hs.2
        change (∑ v ∈ m.support, m v * (v.2 + 1)) = j + 1 at hn
        exact_mod_cast hn
      rw [hh, div_self (by positivity : (j : ℝ) + 1 ≠ 0)]
    calc
      _ ≤ ∑ v ∈ m.support, ((m v : ℝ) * ((v.2 : ℝ) + 1) / ((j : ℝ) + 1)) *
          ‖riccatiJetFunction u v x‖ ^ (2 * ((j : ℝ) + 1) / ((v.2 : ℝ) + 1)) :=
        weighted_monomial_sq_le j m hs.2 _ (fun _ => norm_nonneg _)
      _ ≤ ∑ v ∈ m.support, ((m v : ℝ) * ((v.2 : ℝ) + 1) / ((j : ℝ) + 1)) * T := by
        apply Finset.sum_le_sum
        intro v hv
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [norm_riccatiJetFunction_eq]
        exact Finset.single_le_sum
          (f := fun k : ℕ => ‖iteratedDeriv k u x‖ ^
            (2 * ((j : ℝ) + 1) / ((k : ℝ) + 1)))
          (fun k _ => Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.mem_range.mpr (firstComponentRemainder_order_lt j m hm v hv))
      _ = T := by rw [← Finset.sum_mul, hw, one_mul]
  let y : (Jet →₀ ℕ) → ℝ := fun m => c m * ∏ v ∈ m.support, ‖riccatiJetFunction u v x‖ ^ m v
  have hev : riccatiJetEvaluation u x P = ∑ m ∈ P.support,
      (P.coeff m : ℂ) * ∏ v ∈ m.support, riccatiJetFunction u v x ^ m v := by
    exact MvPolynomial.eval₂_eq (Int.castRingHom ℂ) (fun v => riccatiJetFunction u v x) P
  have hn : ‖riccatiJetEvaluation u x P‖ ≤ ∑ m ∈ P.support, y m := by
    rw [hev]
    have hh := norm_sum_le P.support (fun m =>
      (P.coeff m : ℂ) * ∏ v ∈ m.support, riccatiJetFunction u v x ^ m v)
    simpa only [norm_mul, norm_prod, norm_pow] using hh
  have hy : (∑ m ∈ P.support, y m) ^ 2 ≤ (P.support.card : ℝ) * ∑ m ∈ P.support, y m ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq P.support (fun _ => (1 : ℝ)) y
  calc
    _ ≤ (∑ m ∈ P.support, y m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn _
    _ ≤ (P.support.card : ℝ) * ∑ m ∈ P.support, y m ^ 2 := hy
    _ ≤ (P.support.card : ℝ) * ∑ m ∈ P.support, c m ^ 2 * T := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro m hm
      dsimp only [y]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hmono m hm) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Absorption of the finite first-component remainder gives the top-order
estimate, with a constant independent of L and u. -/
theorem top_derivative_integral_le_periodCharge (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : ℝ) (u : ℝ → ℂ), 0 < L →
      ContDiff ℝ ∞ u → Function.Periodic u L →
      (∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2) ≤ K * periodCharge j L u := by
  classical
  obtain ⟨B, hB, hrem⟩ := firstComponentRemainder_pointwise_bound j
  let eps : ℝ := 1 / (4 * (B + 1) * ((j : ℝ) + 1))
  have heps : 0 < eps := by dsimp [eps]; positivity
  choose C hC hsmall using (fun k : Fin j => periodic_integral_absorption j k.val k.isLt eps heps)
  let S : ℝ := ∑ k : Fin j, C k
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => hC k
  refine ⟨4 + 4 * B * S, by positivity, fun L u hL hu hp => ?_⟩
  let D : ℝ := ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2
  let A : ℝ := ∫ x in (0 : ℝ)..L, ‖u x‖ ^ (2 * j + 2)
  let I : ℕ → ℝ := fun k => ∫ x in (0 : ℝ)..L, ‖iteratedDeriv k u x‖ ^
    (2 * ((j : ℝ) + 1) / ((k : ℝ) + 1))
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
  have hQ : 0 ≤ periodCharge j L u := periodCharge_nonneg j L hL.le u
  have hA : A ≤ periodCharge j L u := integral_field_pow_le_periodCharge j L hL.le u hu
  have hct (k : ℕ) : Continuous (fun x => ‖iteratedDeriv k u x‖ ^
      (2 * ((j : ℝ) + 1) / ((k : ℝ) + 1))) :=
    (hu.continuous_iteratedDeriv k (by exact_mod_cast le_top)).norm.rpow_const
      (fun _ => Or.inr (by positivity))
  have hcs : Continuous (fun x => ∑ k ∈ Finset.range j, ‖iteratedDeriv k u x‖ ^
      (2 * ((j : ℝ) + 1) / ((k : ℝ) + 1))) :=
    continuous_finsetSum _ fun k _ => hct k
  have hpoint (x : ℝ) : ‖iteratedDeriv j u x‖ ^ 2 ≤ 2 * density j u x +
      2 * B * ∑ k ∈ Finset.range j, ‖iteratedDeriv k u x‖ ^
        (2 * ((j : ℝ) + 1) / ((k : ℝ) + 1)) := by
    have h1 := top_derivative_sq_le_riccati_and_remainder j u x
    have h2 := riccati_sq_le_density hu j x
    have h3 := hrem u x
    linarith only [h1, h2, h3]
  have hint : D ≤ 2 * periodCharge j L u + 2 * B * ∑ k ∈ Finset.range j, I k := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) hL.le
      (((hu.continuous_iteratedDeriv j (by exact_mod_cast le_top)).norm.pow 2).intervalIntegrable 0 L)
      (((continuous_const.mul (continuous_density hu j)).add
        (continuous_const.mul hcs)).intervalIntegrable 0 L) (fun x _ => hpoint x)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hh
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum] at hh
    · exact hh
    · intro k _
      exact (hct k).intervalIntegrable 0 L
    · exact ((continuous_density hu j).intervalIntegrable 0 L).const_mul 2
    · exact (hcs.intervalIntegrable 0 L).const_mul (2 * B)
  have hsum : (∑ k ∈ Finset.range j, I k) ≤ (j : ℝ) * eps * D + S * A := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ ≤ ∑ k : Fin j, (eps * D + C k * A) :=
        Finset.sum_le_sum (fun k _ => hsmall k L u hL hu hp)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul]
        dsimp only [S]
        ring
  have hcoeff : 2 * B * (j : ℝ) * eps ≤ 1 / 2 := by
    dsimp only [eps]
    rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 4 * (B + 1) * ((j : ℝ) + 1))]
    nlinarith only [hB, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hs := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * B)
  have ha := mul_le_mul_of_nonneg_left hA (mul_nonneg hB hS)
  have hd := mul_le_mul_of_nonneg_right hcoeff hD
  change D ≤ (4 + 4 * B * S) * periodCharge j L u
  nlinarith only [hint, hs, ha, hd]

/-- Fixed-order period-independent coercivity, with the exact independently approved type. -/
theorem fixed_charge_coercivity :
    ∀ j : ℕ, ∃ C : ℝ,
      -- ∫₀ᴸ |u^{(k)}|^{2(j+1)/(k+1)} ≤ C_j Q_{2j,L}(u) for every L > 0, smooth L-periodic u, 0 ≤ k ≤ j
      (∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        ∀ k : ℕ, k ≤ j →
          ∫ x in (0 : ℝ)..L, ‖iteratedDeriv k u x‖ ^ ((2 * ((j : ℝ) + 1)) / ((k : ℝ) + 1)) ≤
            C * periodCharge j L u) ∧
      -- in particular ‖u^{(j)}‖₂² + ‖u‖_{2j+2}^{2j+2} ≤ C_j Q_{2j,L} (same constant after enlarging)
      (∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        (∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2) + (∫ x in (0 : ℝ)..L, ‖u x‖ ^ (2 * j + 2)) ≤
          C * periodCharge j L u) := by
  classical
  intro j
  obtain ⟨K, hK, htop⟩ := top_derivative_integral_le_periodCharge j
  choose C hC hlow using
    (fun k : Fin j => periodic_integral_absorption j k.val k.isLt 1 zero_lt_one)
  let S : ℝ := ∑ k : Fin j, C k
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => hC k
  refine ⟨K + S + 1, ?_, ?_⟩
  · intro L u hL hu hp k hk
    have hQ := periodCharge_nonneg j L hL.le u
    have hD := htop L u hL hu hp
    by_cases hkj : k = j
    · subst k
      have hexp : 2 * ((j : ℝ) + 1) / ((j : ℝ) + 1) = 2 := by
        field_simp
      rw [hexp]
      simp only [Real.rpow_two]
      exact hD.trans (mul_le_mul_of_nonneg_right (by linarith only [hS]) hQ)
    · have hlt : k < j := lt_of_le_of_ne hk hkj
      have hlo := hlow ⟨k, hlt⟩ L u hL hu hp
      have hA := integral_field_pow_le_periodCharge j L hL.le u hu
      have hck : C ⟨k, hlt⟩ ≤ S := Finset.single_le_sum (f := C)
        (fun k _ => hC k) (Finset.mem_univ (⟨k, hlt⟩ : Fin j))
      have hmul := mul_le_mul_of_nonneg_left hA (hC ⟨k, hlt⟩)
      have hmul2 := mul_le_mul_of_nonneg_right hck hQ
      simp only [one_mul] at hlo
      nlinarith only [hlo, hD, hmul, hmul2, hQ]
  · intro L u hL hu hp
    have hD := htop L u hL hu hp
    have hA := integral_field_pow_le_periodCharge j L hL.le u hu
    have hQ := periodCharge_nonneg j L hL.le u
    have hmul := mul_nonneg hS hQ
    nlinarith only [hD, hA, hmul]

end NlsGge.Hierarchy.Positive
